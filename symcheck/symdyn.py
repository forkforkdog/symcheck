#!/usr/bin/env python3
"""symdyn: dynamic cross-check of symcheck.py, with no Slither in the loop.

  gen      write one forge wrapper per spec contract: each prove_X gets a fuzz test that runs
           prove_X(args) under vm.startDebugTraceRecording and dumps the opcodes that matter
           (SLOAD/SSTORE/KECCAK256/CALL*/env) to a log file, one block per fuzz run.
  analyze  read the logs: for every SLOAD inside a call from the test into a contract, who
           wrote that slot last before the read:
             nobody            -> CONCRETE  (setUp value)
             vm.store by test  -> STORED    (value varies across runs: SYMBOLIC; same: FIXED)
             the contract      -> WRITTEN   (written by an earlier call / earlier in the call)
           Slots are named from the KECCAK256 preimages seen in the same run and the layout,
           keys from the test's own arguments of that run.
  compare  line up every dynamic read with the static verdict of symcheck.py.

Only paths the fuzzer executes are seen: dynamic is a lower bound on reads, static an upper
bound. A read seen dynamically but missing (or classified the other way) statically is a
disagreement and is listed first.
"""
import argparse
import glob
import json
import os
import re
import sys
from collections import OrderedDict, defaultdict

from Crypto.Hash import keccak

VM = 0x7109709ECFA91A80626FF3989D68F67F5B1DD12D
CONSOLE = 0x000000000000000000636F6E736F6C652E6C6F67
OPS = {0x54: 'SLOAD', 0x55: 'SSTORE', 0x5c: 'TLOAD', 0x5d: 'TSTORE', 0x20: 'KECCAK256', 0xf1: 'CALL', 0xfa: 'STATICCALL',
       0xf4: 'DELEGATECALL', 0xf2: 'CALLCODE', 0x42: 'TIMESTAMP', 0x43: 'NUMBER', 0x46: 'CHAINID', 0x31: 'BALANCE',
       0x47: 'SELFBALANCE', 0x32: 'ORIGIN', 0x41: 'COINBASE', 0x44: 'PREVRANDAO', 0x48: 'BASEFEE', 0x3a: 'GASPRICE',
       0x45: 'GASLIMIT', 0x4a: 'BLOBBASEFEE', 0xfd: 'REVERT', 0xfe: 'INVALID'}
ENV_OPS = {'TIMESTAMP': 'block.timestamp', 'NUMBER': 'block.number', 'CHAINID': 'block.chainid', 'ORIGIN': 'tx.origin',
           'COINBASE': 'block.coinbase', 'PREVRANDAO': 'block.prevrandao', 'BASEFEE': 'block.basefee',
           'GASPRICE': 'tx.gasprice', 'GASLIMIT': 'block.gaslimit', 'BLOBBASEFEE': 'block.blobbasefee',
           'BALANCE': 'balance', 'SELFBALANCE': 'balance'}
ENV_CHEATS = {'warp(uint256)': 'block.timestamp', 'roll(uint256)': 'block.number', 'chainId(uint256)': 'block.chainid',
              'fee(uint256)': 'block.basefee', 'txGasPrice(uint256)': 'tx.gasprice', 'coinbase(address)': 'block.coinbase',
              'prevrandao(bytes32)': 'block.prevrandao', 'prevrandao(uint256)': 'block.prevrandao'}


def k256(b):
    h = keccak.new(digest_bits=256)
    h.update(b)
    return int.from_bytes(h.digest(), 'big')


def sel(sig):
    return k256(sig.encode())>> 224


CHEAT = {sel(s): s for s in ['store(address,bytes32,bytes32)', 'load(address,bytes32)', 'prank(address)',
                             'prank(address,address)', 'startPrank(address)', 'startPrank(address,address)',
                             'stopPrank()', 'deal(address,uint256)', 'etch(address,bytes)', 'assume(bool)',
                             'mockCall(address,bytes,bytes)', 'mockCall(address,uint256,bytes,bytes)', 'expectRevert()',
                             'setArbitraryStorage(address)', 'copyStorage(address,address)'] + list(ENV_CHEATS)}

ORDER = ['CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE', 'FIXED', 'SYMBOLIC']


# ---------------------------------------------------------------- gen
DUMP = r'''
    function _symdynDump(string memory file, Vm.DebugStep[] memory s) internal {
        for (uint256 i; i < s.length; i++) {
            uint8 op = s[i].opcode;
            bool mem = op == 0x20 || op == 0xf1 || op == 0xfa || op == 0xf4 || op == 0xf2;
            if (!(mem || op == 0x54 || op == 0x55 || op == 0x5c || op == 0x5d || op == 0x42 || op == 0x43 || op == 0x46
                    || op == 0x31 || op == 0x47 || op == 0x32 || op == 0x41 || op == 0x44 || op == 0x48 || op == 0x3a
                    || op == 0x45 || op == 0x4a || op == 0xfd || op == 0xfe)) continue;
            string memory line = string.concat(vm.toString(uint256(op)), " ", vm.toString(uint256(s[i].depth)), " ",
                vm.toString(s[i].contractAddr));
            for (uint256 j; j < s[i].stack.length && j < 7; j++) {
                line = string.concat(line, " ", vm.toString(bytes32(s[i].stack[j])));
            }
            if (mem) line = string.concat(line, " M", vm.toString(s[i].memoryInput));
            vm.writeLine(file, line);
        }
    }
'''


def gen(args):
    data = json.load(open(args.static))
    by_contract = OrderedDict()
    for t in data['tests']:
        m = t['meta']
        if args.match and args.match not in m['function']:
            continue
        by_contract.setdefault((m['contract'], m['file']), []).append(t)
    os.makedirs(args.outdir, exist_ok=True)
    os.makedirs(args.logdir, exist_ok=True)
    for (cname, path), tests in by_contract.items():
        rel = os.path.relpath(path, args.outdir)
        lines = ['// SPDX-License-Identifier: MIT', '// generated by symdyn.py gen: do not edit', 'pragma solidity ^0.8.0;',
                 'import "%s";' % rel, '', 'contract SymDyn_%s is %s {' % (cname, cname), DUMP]
        for t in tests:
            m = t['meta']
            ps = []
            for p in m['params']:
                ps.append('%s%s %s' % (p['type'], ' memory' if p['ref'] else '', p['name']))
            argn = ', '.join(p['name'] for p in m['params'])
            ps.append('uint8 symdynMode_')
            shrink = ['        if (symdynMode_ % 2 == 1) {',
                      '            uint256 symdynBits_ = 4 + 4 * ((uint256(symdynMode_) / 2) % 4);']
            for wname, wtype in zip(m['arg_words'], m.get('arg_types', [])):
                if wname and wtype.startswith('uint'):
                    shrink.append('            %s = %s(%s %% (uint256(1) << symdynBits_));' % (wname, wtype, wname))
            shrink.append('        }')
            logf = os.path.join(args.logdir, '%s.%s' % (cname, m['function']))
            body = ['    function test_symdyn_%s(%s) public {' % (m['function'], ', '.join(ps)),
                    '        string memory symdynFile_ = string.concat("%s.", vm.toString(vm.randomBytes8()), ".run");' % logf,
                    '        vm.writeLine(symdynFile_, string.concat("RUN ", vm.toString(address(this))));']
            body += shrink
            for oname in sorted(m['owners']):
                body.append('        vm.writeLine(symdynFile_, string.concat("OWNER %s ", vm.toString(address(%s))));' % (oname, oname))
            body += ['        vm.startDebugTraceRecording();',
                     '        try this.%s(%s) {} catch {}' % (m['function'], argn),
                     '        Vm.DebugStep[] memory symdynSteps_ = vm.stopAndReturnDebugTraceRecording();',
                     '        _symdynDump(symdynFile_, symdynSteps_);',
                     '        vm.writeLine(symdynFile_, "END");',
                     '    }', '']
            lines += body
        lines.append('}')
        out = os.path.join(args.outdir, 'SymDyn_%s.t.sol' % cname)
        open(out, 'w').write('\n'.join(lines) + '\n')
        print('wrote', out, len(tests), 'tests')



# ---------------------------------------------------------------- probe (runtime bindings)
PROBE_HELPER = r"""
    function _symprobe(string memory f, string memory name, address a) internal {
        bytes memory c = a.code;
        vm.writeLine(f, string.concat("OWNER ", name, " ", vm.toString(a), " ", vm.toString(c)));
        if (c.length > 0 && c.length < 160) {
            // a proxy / clone: log the code of every address pushed by PUSH20
            for (uint256 i; i + 21 <= c.length; i++) {
                if (uint8(c[i]) == 0x73) {
                    address impl;
                    assembly {
                        impl := shr(96, mload(add(add(c, 33), i)))
                    }
                    vm.writeLine(f, string.concat("IMPL ", name, " ", vm.toString(impl), " ", vm.toString(impl.code)));
                }
            }
        }
    }
"""


def probe_gen(args):
    """One test per test contract that logs, after setUp, the address and code behind every
    address-typed state variable."""
    data = json.load(open(args.static))
    by_contract = OrderedDict()
    for t in data['tests']:
        m = t['meta']
        e = by_contract.setdefault(m['contract'], dict(file=m['file'], vars=set()))
        e['vars'] |= set(m.get('addr_vars', [])) | set(m.get('owners', {}))
    os.makedirs(args.outdir, exist_ok=True)
    os.makedirs(args.logdir, exist_ok=True)
    for cname, e in by_contract.items():
        rel = os.path.relpath(e['file'], args.outdir)
        logf = os.path.join(args.logdir, '%s.probe' % cname)
        body = ['// SPDX-License-Identifier: MIT', '// generated by symdyn.py probe: do not edit', 'pragma solidity ^0.8.0;',
                'import "%s";' % rel, '', 'contract SymProbe_%s is %s {' % (cname, cname), PROBE_HELPER,
                '    function test_symprobe() public {',
                '        string memory f = "%s";' % logf,
                '        vm.writeLine(f, string.concat("TEST ", vm.toString(address(this))));']
        for v in sorted(e['vars']):
            body.append('        _symprobe(f, "%s", address(%s));' % (v, v))
        body += ['    }', '}']
        open(os.path.join(args.outdir, 'SymProbe_%s.t.sol' % cname), 'w').write('\n'.join(body) + '\n')
    print('wrote %d probes' % len(by_contract))


def code_selectors(code):
    """PUSH4 operands of runtime code (walking opcodes, skipping push data)."""
    out, i = set(), 0
    while i < len(code):
        op = code[i]
        if 0x60 <= op <= 0x7f:
            n = op - 0x5f
            if op == 0x63 and i + 5 <= len(code):
                out.add(int.from_bytes(code[i + 1:i + 5], 'big'))
            i += 1 + n
        else:
            i += 1
    return out


def probe_bind(args):
    """Bindings: for each test variable, the contract whose external selectors all appear in the
    code at its address (through a clone/proxy: in its implementation); variables with the same
    address are aliases."""
    data = json.load(open(args.static))
    sigsets = {c: {sel(x) for x in ss} for c, ss in data['signatures'].items() if ss}
    kinds = data.get('contract_kinds', {})
    out, report = {}, []
    for f in sorted(glob.glob(os.path.join(args.logdir, '*.probe'))):
        cname = os.path.basename(f)[:-len('.probe')]
        owners = OrderedDict()
        impls = defaultdict(list)
        for line in open(f):
            parts = line.split()
            if parts and parts[0] == 'OWNER' and len(parts) >= 3:
                owners[parts[1]] = (int(parts[2], 16), bytes.fromhex(parts[3][2:]) if len(parts) > 3 else b'')
            elif parts and parts[0] == 'IMPL' and len(parts) >= 4:
                code = bytes.fromhex(parts[3][2:])
                if code:
                    impls[parts[1]].append(code)
        first_at = {}
        b = {}
        for name in sorted(owners):
            addr, code = owners[name]
            ent = dict(addr=hex(addr))
            if addr in first_at:
                ent['alias_of'] = first_at[addr]
            else:
                first_at[addr] = name
            codes = impls.get(name) or [code]
            best = None
            for c in codes:
                pushes = code_selectors(c)
                if not pushes:
                    continue
                fits = [(len(ss), cn) for cn, ss in sigsets.items() if ss <= pushes and kinds.get(cn, 'contract') == 'contract']
                if fits:
                    top = max(n for n, _ in fits)
                    names = sorted(cn for n, cn in fits if n == top)
                    best = names
                    break
            if best and len(best) == 1:
                ent['impl'] = best[0]
            elif best:
                ent['ambiguous'] = best[:6]
            elif addr == 0:
                ent['note'] = 'address 0 after setUp'
            elif not code:
                ent['note'] = 'no code'
            b[name] = ent
            report.append('%-34s %-22s %s %s' % (cname, name, ent.get('impl') or ent.get('ambiguous') or ent.get('note') or '?',
                                                  ('= ' + ent['alias_of']) if 'alias_of' in ent else ''))
        out[cname] = b
    json.dump(out, open(args.out, 'w'), indent=1)
    print('\n'.join(report))
    print('wrote', args.out)


# ---------------------------------------------------------------- analyze
class Step:
    __slots__ = ('op', 'depth', 'addr', 'stack', 'mem')


def parse_log(path):
    runs = []
    for f in sorted(glob.glob(path + '.*.run')):
        runs += parse_one(f)
    return runs


def parse_one(path):
    runs, cur = [], None
    for line in open(path, errors='replace'):
        line = line.rstrip('\n')
        if line.startswith('RUN '):
            if cur is not None:
                raise SystemExit('%s: RUN inside RUN (interleaved log)' % path)
            cur = dict(test=int(line[4:], 16), owners={}, steps=[])
            continue
        if cur is None:
            continue
        if line.startswith('OWNER '):
            _, n, a = line.split()
            cur['owners'][int(a, 16)] = n
            continue
        if line == 'END':
            runs.append(cur)
            cur = None
            continue
        parts = line.split(' ')
        s = Step()
        s.op = OPS.get(int(parts[0]), parts[0])
        s.depth = int(parts[1])
        s.addr = int(parts[2], 16)
        s.stack, s.mem = [], b''
        for x in parts[3:]:
            if x.startswith('M'):
                s.mem = bytes.fromhex(x[3:]) if len(x) > 3 else b''
            elif x.startswith('0x'):
                s.stack.append(int(x, 16))
        cur['steps'].append(s)
    return runs


def words(b):
    return [int.from_bytes(b[i:i + 32].ljust(32, b'\0'), 'big') for i in range(0, len(b), 32)]


class RunNamer:
    def __init__(self, meta, data, run, owner_contract):
        self.meta = meta
        self.layouts = data['layouts']
        self.consts = {int(k): v for k, v in data['const_names'].items()}
        self.abs_slots = {int(k): v for k, v in data.get('abs_slots', {}).items()}
        self.pre = {}
        self.run = run
        self.owner_contract = owner_contract  # addr -> contract name
        self.argvals = defaultdict(list)

    def set_args(self, calldata):
        ws = words(calldata[4:])
        for name, w in zip(self.meta['arg_words'], ws):
            if name is not None:
                self.argvals[w].append(name)

    def key(self, w):
        names = list(self.argvals.get(w, []))
        if w == self.run['test']:
            names.append('address(this)')
        if w in self.run['owners']:
            names.append(self.run['owners'][w])
        if w in self.consts:
            names.append(self.consts[w])
        if names:
            return '|'.join(sorted(set(names)))
        return hex(w) if w > 0xffff else str(w)

    def slot(self, addr, s, depth=0):
        cname = self.owner_contract.get(addr)
        lay = self.layouts.get(cname, {}) if cname else {}
        if s < (1 << 64):
            fs = lay.get(str(s))
            if fs:
                return '|'.join(n for (_o, _z, n) in sorted(fs))
            return 'slot %d' % s
        if s in self.abs_slots:
            return '|'.join(n for (_o, _z, n) in sorted(self.abs_slots[s]))
        if s in self.consts:
            return 'slot ' + self.consts[s]
        if depth > 6:
            return hex(s)
        if s in self.pre:
            p = self.pre[s]
            if len(p) == 64:
                k, base = words(p)
                return '%s[%s]' % (self.slot(addr, base, depth + 1), self.key(k))
            if len(p) == 32:
                return '%s.data' % self.slot(addr, words(p)[0], depth + 1)
            return 'keccak(%s)' % p.hex()
        for i in range(1, 300):
            b = s - i
            if b in self.pre:
                p = self.pre[b]
                if len(p) == 32:
                    return '%s[%d]' % (self.slot(addr, words(p)[0], depth + 1), i)
                if len(p) == 64:
                    k, base = words(p)
                    return '%s[%s]+%d' % (self.slot(addr, base, depth + 1), self.key(k), i)
        return hex(s)


U256 = (1 << 256) - 1
BINOP = {'+': lambda a, b: (a + b) & U256, '-': lambda a, b: (a - b) & U256, '*': lambda a, b: (a * b) & U256,
         '/': lambda a, b: a // b if b else 0, '%': lambda a, b: a % b if b else 0, '**': lambda a, b: pow(a, b, 1 << 256),
         '&': lambda a, b: a & b, '|': lambda a, b: a | b, '^': lambda a, b: a ^ b,
         '<<': lambda a, b: (a << b) & U256 if b < 256 else 0, '>>': lambda a, b: a >> b if b < 256 else 0,
         '==': lambda a, b: int(a == b), '!=': lambda a, b: int(a != b), '<': lambda a, b: int(a < b), '>': lambda a, b: int(a > b),
         '<=': lambda a, b: int(a <= b), '>=': lambda a, b: int(a >= b), '&&': lambda a, b: int(bool(a and b)), '||': lambda a, b: int(bool(a or b))}


def evaluate(t, ctx, limit=256):
    """Concrete values a static term can take in one run (set), or None if not computable."""
    if not isinstance(t, list) or not t:
        return None
    tag = t[0]
    if tag == 'k':
        return {t[1]}
    if tag == 'p':
        v = ctx['args'].get(t[1])
        return None if v is None else {v}
    if tag == 'this':
        return {ctx['T']}
    if tag == 'tv':
        a = ctx['owner_addr'].get(t[1])
        return None if a is None else {a}
    if tag == 'kec':
        parts = [evaluate(x, ctx, limit) for x in t[1]]
        if any(p is None for p in parts):
            return None
        out = {b''}
        for p in parts:
            out = {o + v.to_bytes(32, 'big') for o in out for v in p}
            if len(out) > limit:
                return None
        return {k256(o) for o in out}
    if tag == 'kecb':
        parts = [evaluate(x, ctx, limit) for x in t[1]]
        if any(p is None for p in parts):
            return None
        out = {b''}
        for p in parts:
            out = {o + v.to_bytes(32, 'big') for o in out for v in p}
            if len(out) > limit:
                return None
        return {k256(o[:t[2]]) for o in out}
    if tag == 'op' and t[1] in BINOP:
        a, b = evaluate(t[2], ctx, limit), evaluate(t[3], ctx, limit)
        if a is None or b is None or len(a) * len(b) > limit:
            return None
        return {BINOP[t[1]](x, y) for x in a for y in b}
    if tag == 'op1':
        a = evaluate(t[2], ctx, limit)
        if a is None:
            return None
        if t[1] == '~':
            return {(~x) & U256 for x in a}
        if t[1] == '!':
            return {int(not x) for x in a}
        return None
    if tag == 'phi':
        out = set()
        for alt in t[1]:
            v = evaluate(alt, ctx, limit)
            if v is None:
                return None
            out |= v
        return out
    return None


def analyze_test(path, meta, data):
    """Per run: the context (args, addresses) and every SLOAD/env read inside a call from the test."""
    runs = parse_log(path)
    sigs = {}
    for cname, ss in data['signatures'].items():
        sigs[cname] = {sel(x): x.split('(')[0] for x in ss}
    out_runs = []
    for run in runs:
        T = run['test']
        owner_contract = {a: meta['owners'].get(n) for a, n in run['owners'].items()}
        nm = RunNamer(meta, data, run, owner_contract)
        for s in run['steps']:
            if s.op == 'KECCAK256':
                nm.pre[k256(s.mem)] = s.mem
        args = {}
        last = {}
        journal = []  # (key, previous writer) to undo writes of a reverted frame
        frames = []  # (depth of the callee frame, journal length when it was entered)
        env_set = {}
        active = []
        started = False
        reads, envs, calls = [], [], []

        def write(key, val):
            journal.append((key, last.get(key, None)))
            last[key] = val
        for s in run['steps']:
            while active and s.depth <= active[-1][0]:
                active.pop()
            while frames and s.depth < frames[-1][0]:
                frames.pop()  # frame returned normally: its writes stay
            if s.op in ('REVERT', 'INVALID'):
                while frames and frames[-1][0] > s.depth:
                    frames.pop()
                if frames and frames[-1][0] == s.depth:
                    _d, mark = frames.pop()
                    while len(journal) > mark:
                        key, prev = journal.pop()
                        if prev is None:
                            last.pop(key, None)
                        else:
                            last[key] = prev
                continue
            if s.op in ('CALL', 'STATICCALL', 'DELEGATECALL', 'CALLCODE'):
                to = s.stack[1] if len(s.stack) > 1 else None
                if to not in (VM, CONSOLE):
                    frames.append((s.depth + 1, len(journal)))
                if s.addr == T and to == T and not started:
                    nm.set_args(s.mem)
                    for name, w in zip(meta['arg_words'], words(s.mem[4:])):
                        if name is not None:
                            args[name] = w
                    started = True
                    continue
                if s.addr == T and to == VM and len(s.mem) >= 4:
                    name = CHEAT.get(int.from_bytes(s.mem[:4], 'big'))
                    w = words(s.mem[4:])
                    if name == 'store(address,bytes32,bytes32)' and len(w) >= 3:
                        write((w[0], w[1]), ('test', w[2]))
                    elif name in ENV_CHEATS and w:
                        env_set[ENV_CHEATS[name]] = w[0]
                    continue
                if s.addr == T and to not in (VM, CONSOLE, T) and not active:
                    fn = '?'
                    if len(s.mem) >= 4:
                        cs = int.from_bytes(s.mem[:4], 'big')
                        fn = sigs.get(owner_contract.get(to), {}).get(cs, '0x%08x' % cs)
                    active.append((s.depth, fn, to))
                    calls.append(fn)
                continue
            if s.op in ('SSTORE', 'TSTORE') and s.addr != T and len(s.stack) >= 2:
                write((s.addr, s.stack[0]), ('contract', s.stack[1]))
                continue
            if not active:
                continue
            fn = active[0][1]
            if s.op in ('SLOAD', 'TLOAD') and s.stack:
                w = last.get((s.addr, s.stack[0]))
                cls = 'CONCRETE' if w is None else ('STORED' if w[0] == 'test' else 'WRITTEN')
                reads.append(dict(fn=fn, addr=s.addr, slot=s.stack[0], cls=cls,
                                  stored=w[1] if w is not None and w[0] == 'test' else None,
                                  name=nm.slot(s.addr, s.stack[0])))
            elif s.op in ENV_OPS:
                en = ENV_OPS[s.op]
                envs.append(dict(fn=fn, name=en, value=env_set.get(en)))
        ctx = dict(T=T, args=args, owner_addr={n: a for a, n in run['owners'].items()})
        out_runs.append(dict(ctx=ctx, reads=reads, envs=envs, calls=calls, started=started))
    return out_runs


def compare_runs(static_t, runs):
    rows = static_t['reads']
    writes = [w for w in static_t.get('writes', []) if w['kind'] in ('packed', 'string')]
    hits = defaultdict(lambda: dict(classes=defaultdict(int), stored=set(), runs=0))
    unmatched = OrderedDict()
    rmw = OrderedDict()
    unevaluable = set()
    for run in runs:
        ctx = run['ctx']
        cache = {}

        def slots_of(item):
            key = id(item)
            if key not in cache:
                own = evaluate(item['owner_term'], ctx)
                sl = evaluate(item['slot_term'], ctx)
                cache[key] = (own, sl)
            return cache[key]
        seen_rows = set()
        for d in run['reads']:
            matched = False
            for i, r in enumerate(rows):
                if fn_of(r['ctx']) != d['fn']:
                    continue
                own, sl = slots_of(r)
                if own is None or sl is None:
                    unevaluable.add(i)
                    continue
                if d['addr'] in own and d['slot'] in sl:
                    h = hits[i]
                    h['classes'][d['cls']] += 1
                    if d['stored'] is not None:
                        h['stored'].add(d['stored'])
                    if i not in seen_rows:
                        h['runs'] += 1
                        seen_rows.add(i)
                    matched = True
            if matched:
                continue
            for w in writes:
                if fn_of(w['ctx']) != d['fn']:
                    continue
                own, sl = slots_of(w)
                if own is not None and sl is not None and d['addr'] in own and d['slot'] in sl:
                    rmw.setdefault((d['fn'], d['name'], w['kind']), defaultdict(int))[d['cls']] += 1
                    matched = True
                    break
            if not matched:
                e = unmatched.setdefault((d['fn'], d['name']), dict(classes=defaultdict(int), stored=set()))
                e['classes'][d['cls']] += 1
                if d['stored'] is not None:
                    e['stored'].add(d['stored'])
    results = []
    for i, r in enumerate(rows):
        h = hits.get(i)
        if h is None:
            results.append(('static-only', r, None, 'not executed in these runs' + (' (slot not computable)' if i in unevaluable else '')))
            continue
        cls_d = set(h['classes'])
        scls = set(r['all_classes'])
        verdict, why = 'agree', ''
        rmw_here = [w for w in writes if fn_of(w['ctx']) == fn_of(r['ctx']) and w['slot_term'] == r['slot_term']
                    and w['owner_term'] == r['owner_term']]
        if 'CONCRETE' in cls_d and rmw_here and not scls & {'CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED'}:
            verdict, why = 'agree', 'setUp value read by the read-modify-write of a %s field before the write' % rmw_here[0]['kind']
        elif 'CONCRETE' in cls_d and not scls & {'CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED'}:
            verdict, why = 'DISAGREE', 'the EVM read the setUp value; static says %s' % '/'.join(sorted(scls))
        elif 'STORED' in cls_d and scls == {'CONCRETE'}:
            verdict, why = 'DISAGREE', 'the EVM read a value the test stored; static says CONCRETE'
        elif 'STORED' in cls_d and len(h['stored']) > 1 and scls <= {'FIXED', 'CONCRETE', 'IMMUTABLE'}:
            verdict, why = 'DISAGREE', 'stored value varies across runs; static says %s' % '/'.join(sorted(scls))
        elif 'STORED' in cls_d and len(h['stored']) == 1 and h['classes']['STORED'] >= 3 and scls == {'SYMBOLIC'} and 'CONCRETE' not in cls_d:
            verdict, why = 'weak', 'same stored value in all %d stored reads (narrow argument?)' % h['classes']['STORED']
        elif scls & {'CONCRETE'} and cls_d == {'STORED'}:
            verdict, why = 'weak', 'static CONCRETE on some path, EVM always read a stored value'
        results.append((verdict, r, h, why))
    for (fn, name), e in unmatched.items():
        results.append(('DISAGREE', dict(ctx=fn + '(', slot=name, cls='-', all_classes=[]), dict(classes=e['classes'], stored=e['stored'], runs=0),
                        'read seen by the EVM, MISSING in static'))
    for (fn, name, kind), c in rmw.items():
        results.append(('agree', dict(ctx=fn + '(', slot=name, cls='(write)', all_classes=[]), dict(classes=c, stored=set(), runs=0),
                        'read-modify-write of a %s field' % kind))
    return results


def analyze(args):
    data = json.load(open(args.static))
    total = defaultdict(int)
    report = []
    for t in data['tests']:
        m = t['meta']
        if args.match and args.match not in m['function']:
            continue
        path = os.path.join(args.logdir, '%s.%s' % (m['contract'], m['function']))
        if not glob.glob(path + '.*.run'):
            print('== %s: no dynamic log' % t['test'])
            total['nolog'] += 1
            continue
        runs = analyze_test(path, m, data)
        res = compare_runs(t, runs)
        n = defaultdict(int)
        for v, *_ in res:
            n[v] += 1
        for k in ('agree', 'weak', 'DISAGREE', 'static-only'):
            total[k] += n[k]
        total['tests'] += 1
        nreads = sum(len(r['reads']) for r in runs)
        print('=' * 110)
        print('%s  runs=%d reads=%d  agree=%d weak=%d DISAGREE=%d static-only=%d' % (
            t['test'], len(runs), nreads, n['agree'], n['weak'], n['DISAGREE'], n['static-only']))
        for verdict, r, h, why in sorted(res, key=lambda x: (['DISAGREE', 'weak', 'agree', 'static-only'].index(x[0]), x[1]['ctx'], x[1]['slot'])):
            if verdict in ('agree', 'static-only') and not args.verbose:
                continue
            dyn = ','.join('%s:%d' % kv for kv in sorted(h['classes'].items())) if h else '-'
            print('  %-11s %-16s %-44s static=%-10s dyn=%-26s %s' % (verdict, fn_of(r['ctx'])[:16], r['slot'][:44], r['cls'], dyn, why))
        # env reads
        envd = defaultdict(set)
        for run in runs:
            for e in run['envs']:
                envd[(e['fn'], e['name'])].add(e['value'])
        for (fn, name), vals in envd.items():
            st_env = [x for x in t['env'] if fn_of(x['ctx']) == fn and x['name'] == name]
            scls = set(x['cls'] for x in st_env)
            dcls = 'SYMBOLIC' if len(vals - {None}) > 1 else 'CONCRETE'
            ok = (dcls in scls) or (name == 'balance' and not st_env) or (dcls == 'CONCRETE' and len(runs) < 3)
            if not ok:
                total['DISAGREE'] += 1
            if not ok or args.verbose:
                print('  %-11s env %-12s %-20s static=%s dyn=%s' % ('agree' if ok else 'DISAGREE', fn[:12], name, '/'.join(sorted(scls)) or '-', dcls))
        report.append(dict(test=t['test'], counts=dict(n), static=t, results=res, runs=len(runs), envd=envd))
    print('=' * 110)
    print('TOTAL tests=%d agree=%d weak=%d DISAGREE=%d static-only=%d no-log=%d' % (
        total['tests'], total['agree'], total['weak'], total['DISAGREE'], total['static-only'], total['nolog']))
    if args.json:
        json.dump([dict(test=r['test'], counts=r['counts'], runs=r['runs']) for r in report], open(args.json, 'w'), indent=1)
    if args.report:
        write_report(args.report, report, total)


BAD = ('CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE')
EXPLAIN = {
    'CONCRETE': 'the test never wrote this slot: hevm uses the one value setUp() left there',
    'MAY-ALIAS': 'the setUp value, unless the key equals a key the test wrote',
    'PARTIAL': 'written by the test on some paths only; the setUp value on the others',
    'UNRESOLVED': 'the tool could not compute the slot or the callee: check by hand',
    'IMMUTABLE': 'in the bytecode: vm.store cannot make it symbolic',
    'FIXED': 'written with a value that depends on no test argument',
    'SYMBOLIC': 'depends on the test arguments listed',
}


def dyn_text(h, runs):
    if h is None:
        return 'not executed in %d runs' % runs
    c = h['classes']
    parts = []
    for k, label in (('CONCRETE', 'setUp'), ('STORED', 'stored'), ('WRITTEN', 'written by call')):
        if c.get(k):
            parts.append('%s %d' % (label, c[k]))
    if h.get('stored') and len(h['stored']) > 1:
        parts.append('%d distinct stored' % len(h['stored']))
    return ', '.join(parts)


def write_report(path, report, total):
    L = []
    L.append('# symcheck: which storage each hevm test leaves concrete')
    L.append('')
    L.append('Static: Slither IR abstract interpretation (every path). Dynamic: the same test run concretely '
             'by forge with debug traces; "EVM" columns count what the reads actually returned. '
             'Cross-check: agree=%d weak=%d DISAGREE=%d over %d tests.' % (total['agree'], total['weak'], total['DISAGREE'], total['tests']))
    L.append('')
    L.append('| class | meaning |')
    L.append('|---|---|')
    for k in ['CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE', 'FIXED', 'SYMBOLIC']:
        L.append('| %s | %s |' % (k, EXPLAIN[k]))
    L.append('')
    L.append('## Summary')
    L.append('')
    L.append('| test | verdict | concrete | may-alias | partial | unresolved | env concrete | cross-check |')
    L.append('|---|---|---|---|---|---|---|---|')
    for r in report:
        st = r['static']
        main = [x for x in st['reads'] if not x.get('observer')]
        cnt = lambda c: sum(1 for x in main if x['cls'] == c)
        unr = cnt('UNRESOLVED') + len(st['unresolved'])
        envc = sum(1 for e in st['env'] if e['cls'] == 'CONCRETE')
        bad = cnt('CONCRETE') + cnt('MAY-ALIAS') + cnt('PARTIAL') + unr + cnt('IMMUTABLE')
        verdict = 'INCOMPLETE' if not st['complete'] else ('OK' if not bad and not envc else ('CHECK' if bad else 'env only'))
        cc = r['counts']
        L.append('| %s | **%s** | %d | %d | %d | %d | %d | %s |' % (
            st['test'], verdict, cnt('CONCRETE'), cnt('MAY-ALIAS'), cnt('PARTIAL'), unr, envc,
            'DISAGREE %d' % cc.get('DISAGREE', 0) if cc.get('DISAGREE') else 'agree %d' % cc.get('agree', 0)))
    L.append('')
    for r in report:
        st = r['static']
        L.append('## %s' % st['test'])
        L.append('')
        if not st['complete']:
            L.append('**Static analysis incomplete** (limit reached): the lists below are a lower bound.')
            L.append('')
        calls = OrderedDict()
        for c in st['calls']:
            calls.setdefault(c['label'], c)
        L.append('Calls: ' + '; '.join('`%s` as %s%s' % (c['label'], c['sender'], ' (view)' if c['view'] else '') for c in calls.values()))
        L.append('')
        if st['stores']:
            L.append('Test writes: ' + '; '.join('`%s := %s`' % (x['slot'], x['value'][:60]) for x in st['stores'][:30]) +
                     (' … (%d)' % len(st['stores']) if len(st['stores']) > 30 else ''))
            L.append('')
        hits = {}
        extra = []
        for verdict, row, h, why in r['results']:
            if 'slot_term' in row:
                hits[(row['ctx'], row['slot'])] = (verdict, h, why)
            else:
                extra.append((verdict, row, h, why))
        for title, obs in (('Reads by the calls under test', False), ('Reads by view calls (observers)', True)):
            rows = [x for x in st['reads'] if bool(x.get('observer')) == obs]
            if not rows:
                continue
            L.append('**%s**' % title)
            L.append('')
            L.append('| class | slot | in | value / from | EVM (%d runs) | cross-check |' % r['runs'])
            L.append('|---|---|---|---|---|---|')
            order = ['CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE', 'FIXED', 'SYMBOLIC']
            for x in sorted(rows, key=lambda x: (order.index(x['cls']), x['ctx'], x['slot'])):
                v, h, why = hits.get((x['ctx'], x['slot']), ('?', None, ''))
                val = ('from ' + ', '.join(x['deps'])) if x['cls'] == 'SYMBOLIC' else ' ; '.join(x['value'])[:90]
                fn = x['ctx'].split('(')[0]
                L.append('| %s | `%s` | %s | %s | %s | %s |' % (
                    '**%s**' % x['cls'] if x['cls'] in BAD else x['cls'], x['slot'], fn, val.replace('|', '\\|'),
                    dyn_text(h, r['runs']), v + (': ' + why if why and v != 'agree' else '')))
            L.append('')
        if extra:
            L.append('**Reads seen only by the EVM** (missing in static, or read-modify-write)')
            L.append('')
            for verdict, row, h, why in extra:
                L.append('- %s `%s` in %s: %s (%s)' % (verdict, row['slot'], row['ctx'].rstrip('('), why, dyn_text(h, r['runs'])))
            L.append('')
        if st['env'] or r['envd']:
            L.append('**Environment read by the calls**')
            L.append('')
            for e in st['env']:
                L.append('- %s `%s` in %s = %s' % ('**CONCRETE**' if e['cls'] == 'CONCRETE' else e['cls'], e['name'],
                                                   e['ctx'].split('(')[0], ' ; '.join(e['value'])[:60]))
            L.append('')
        for u in st['unresolved']:
            L.append('- UNRESOLVED: %s' % u)
        for n_ in st['notes']:
            L.append('- note: %s' % n_)
        for pn in st['pins']:
            L.append('- pinned by %s: `%s` (%s)' % tuple(pn))
        L.append('')
    open(path, 'w').write('\n'.join(L) + '\n')
    print('wrote', path)



# ---------------------------------------------------------------- compare
def fn_of(ctx):
    m = re.match(r'^[^.]+\.([A-Za-z0-9_]+)\(', ctx)
    return m.group(1) if m else ctx


def name_variants(n):
    """'_balanceOf[from|to]' -> {'_balanceOf[from]', '_balanceOf[to]'}"""
    parts = re.split(r'(\[[^\[\]]*\])', n)
    outs = ['']
    for p in parts:
        if p.startswith('[') and '|' in p:
            alts = p[1:-1].split('|')
            outs = [o + '[' + a + ']' for o in outs for a in alts]
        elif '|' in p and not p.startswith('['):
            alts = p.split('|')
            outs = [o + a for o in outs for a in alts]
        else:
            outs = [o + p for o in outs]
    return set(outs)


def static_name_variants(n):
    # static names packed fields as the field, or 'x@off:size' for non-const slots
    base = re.sub(r'@\d+:\d+$', '', n)
    return {n, base}


def compare(static_t, dyn):
    st_rows = [r for r in static_t['reads']]
    by = defaultdict(list)
    for r in st_rows:
        for v in static_name_variants(r['slot']):
            by[(fn_of(r['ctx']), v)].append(r)
    out = []
    matched_static = set()
    for d in dyn['rows']:
        cands = []
        for v in name_variants(d['slot']):
            cands += by.get((d['fn'], v), [])
        cls_d = set(d['classes'])
        if not cands:
            rmw = [w for w in static_t.get('writes', []) if fn_of(w['ctx']) == d['fn'] and w['kind'] in ('packed', 'string')
                   and name_variants(d['slot']) & set(w['names'])]
            if rmw:
                out.append(('agree', 'read-modify-write of a %s field (static: write)' % rmw[0]['kind'], d, None))
            else:
                out.append(('DISAGREE', 'read seen dynamically, MISSING in static', d, None))
            continue
        for c in cands:
            matched_static.add(id(c))
        scls = set(c['cls'] for c in cands) | set(x for c in cands for x in c['all_classes'])
        verdict, why = 'agree', ''
        if 'CONCRETE' in cls_d and not scls & {'CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED'}:
            verdict, why = 'DISAGREE', 'dynamic saw the setUp value; static says %s' % '/'.join(sorted(scls))
        elif 'STORED' in cls_d and d['stored_kind'] == 'SYMBOLIC' and not scls & {'SYMBOLIC', 'MAY-ALIAS', 'PARTIAL'}:
            verdict, why = 'DISAGREE', 'dynamic saw a test-stored value that varies; static says %s' % '/'.join(sorted(scls))
        elif 'STORED' in cls_d and d['stored_kind'] == 'FIXED?' and d['runs'] > 1 and not scls & {'FIXED', 'PARTIAL', 'MAY-ALIAS'}:
            verdict, why = 'weak', 'stored value was the same in %d runs (fixed or a narrow argument); static says %s' % (d['runs'], '/'.join(sorted(scls)))
        out.append((verdict, why, d, cands))
    not_reached = [r for r in st_rows if id(r) not in matched_static and not r.get('observer')]
    return out, not_reached


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = ap.add_subparsers(dest='cmd', required=True)
    g = sub.add_parser('gen')
    g.add_argument('--static', required=True)
    g.add_argument('--outdir', required=True)
    g.add_argument('--logdir', required=True)
    g.add_argument('--match', default='')
    a = sub.add_parser('analyze')
    a.add_argument('--static', required=True)
    a.add_argument('--logdir', required=True)
    a.add_argument('--match', default='')
    a.add_argument('--json', default='')
    a.add_argument('--report', default='', help='markdown report path (static + dynamic merged)')
    a.add_argument('-v', '--verbose', action='store_true')
    pg = sub.add_parser('probe', help='wrappers that log the code behind each test variable after setUp')
    pg.add_argument('--static', required=True)
    pg.add_argument('--outdir', required=True)
    pg.add_argument('--logdir', required=True)
    pb = sub.add_parser('bind', help='turn probe logs into bindings for symcheck --bindings')
    pb.add_argument('--static', required=True)
    pb.add_argument('--logdir', required=True)
    pb.add_argument('--out', required=True)
    args = ap.parse_args()
    {'gen': gen, 'analyze': analyze, 'probe': probe_gen, 'bind': probe_bind}[args.cmd](args)


if __name__ == '__main__':
    main()

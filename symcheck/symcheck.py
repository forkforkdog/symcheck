#!/usr/bin/env python3
"""symcheck: which storage the contract under test reads in an hevm prove_ test, and
whether the test made each of those slots symbolic.

Static half (Slither IR). For every prove_/check_ function it abstractly interprets the
test body (helpers inlined) and every call it makes into a contract, with ONE shared
storage model:

  * vm.store(target, slot, value)  writes `value` (a term over the test's arguments)
  * the contract's own SSTOREs     write their value terms
  * an SLOAD of a cell that nobody wrote returns ('stf', owner, slot, off, size):
    the CONCRETE value setUp() left there.

Each contract read is then classified from the term it returns:
  CONCRETE   the setUp value on every path: the test never wrote that slot
  PARTIAL    the setUp value on some paths only (store under a condition / phi)
  SYMBOLIC   depends on test arguments (lists which)
  FIXED      written by the test or the contract with a value that depends on no argument
  IMMUTABLE  an immutable: fixed in the bytecode, vm.store cannot change it
  UNRESOLVED the tool could not compute the slot or the callee (check by hand)

Matching of slots is syntactic on terms (keccak(key . slot) etc.), so two slots are the
same only if their keys are the same expression. hevm may still alias two different
symbolic keys (from == to); this tool reports the general case.
"""
import argparse
import json
import os
import sys
import time
from collections import OrderedDict

from slither import Slither
import slither.visitors.slithir.expression_to_slithir as _e2s


def _fix_slither_yul_sload():
    """Slither lowers Yul `sload(x)` / `sstore(x, v)` to a plain read/write of x when x is a state
    variable, assuming x stands for `x.slot`. When x is a CONSTANT (Solady: `sload(_OWNER_SLOT)`,
    ERC-7201 slot constants) x is the slot number, so that lowering drops the storage access. Keep
    those as real sload/sstore calls. The patch checks the exact source it replaces and fails loudly
    if Slither changed."""
    import inspect
    import textwrap
    cls = _e2s.ExpressionToSlithIR
    if getattr(cls, '_symcheck_patched', False):
        return
    src = textwrap.dedent(inspect.getsource(cls._post_call_expression))
    old = 'and isinstance(args[0], StateVariable)\n'
    if src.count(old) != 1:
        raise SystemExit('symcheck: unexpected Slither version (sload lowering not found); pin slither-analyzer 0.11.x')
    src = src.replace(old, "and isinstance(args[0], StateVariable) and not args[0].is_constant\n")
    ns = dict(vars(_e2s))
    exec(compile(src, _e2s.__file__, 'exec'), ns)
    cls._post_call_expression = ns['_post_call_expression']
    cls._symcheck_patched = True


_fix_slither_yul_sload()
from slither.core.cfg.node import NodeType
from slither.core.declarations import Contract, Function, Structure, Enum
from slither.core.declarations.modifier import Modifier
from slither.core.declarations.solidity_variables import SolidityVariable, SolidityVariableComposed
from slither.core.solidity_types import (ArrayType, ElementaryType, MappingType, UserDefinedType)
from slither.core.variables.local_variable import LocalVariable
from slither.core.variables.state_variable import StateVariable
from slither.slithir.operations import (Assignment, Binary, Condition, Delete, EventCall, HighLevelCall,
                                        Index, InitArray, InternalCall, InternalDynamicCall, Length,
                                        LibraryCall, LowLevelCall, Member, NewArray, NewContract,
                                        NewStructure, Return, Send, SolidityCall, Transfer,
                                        TypeConversion, Unary, Unpack)
from slither.slithir.variables import Constant, ReferenceVariable, TemporaryVariable, TupleVariable

U256 = (1 << 256) - 1
VM_ADDR_NAMES = {"vm", "hevm"}  # forge-std Vm instance names

# ---------------------------------------------------------------- terms
# Terms are hashable tuples.
#  ('k', int)                         constant
#  ('p', 'from' | 'f.g1')             test argument (a leaf of symbolic input)
#  ('this',)  ('tv', name)            the test contract / one of its state variables (addresses)
#  ('kec', (t, ...))                  keccak256 of abi.encode(words)
#  ('op', sym, a, b) / ('op1', sym, a)
#  ('phi', frozenset(alts), frozenset(conddeps))
#  ('stf', owner, slot, off, size)    setUp value of a storage field (CONCRETE)
#  ('st', owner, slot)                setUp value of a whole word
#  ('ins', word, off, size, v)        word with a field replaced
#  ('fld', t, off, size)              a field of a symbolic word
#  ('env', name)                      setUp value of an environment variable (concrete)
#  ('u', label, frozenset(deps))      unknown (widened loop var, unmodelled op); keeps deps
#  ('imm', contract, name)            an immutable / code constant
#  ('struct', ((name, term), ...))    in-memory struct
#  ('arr', (term, ...))               in-memory array
#  ('fn', contract_name, function)    function reference (for abi.encodeCall)
#  ('calldata', ...)                  encoded call
#  ('sel', t)                         selector


TRACE = False
BINDINGS = {}  # test contract -> {state var: {addr, impl, alias_of}} from `symdyn.py probe`


def K(n):
    return ('k', int(n) & U256)


def is_k(t):
    return isinstance(t, tuple) and t and t[0] == 'k'


_deps_cache = {}


def deps(t):
    """Test arguments this term depends on (data + control through phi)."""
    if not isinstance(t, tuple) or not t:
        return frozenset()
    e = _deps_cache.get(id(t))  # by identity: hashing a big term tree on every lookup is quadratic
    if e is not None and e[0] is t:
        return e[1]
    tag = t[0]
    if tag == 'p':
        r = frozenset([t[1]])
    elif tag == 'u':
        r = t[2]
    elif tag == 'phi':
        r = frozenset(t[2]).union(*[deps(a) for a in t[1]]) if t[1] else frozenset(t[2])
    elif tag in ('k', 'this', 'tv', 'env', 'stf', 'st', 'imm', 'fn', 'str'):
        r = frozenset()
    elif tag == 'alias':
        r = deps(t[1]).union(*[deps(c) | deps(v) for c, v in t[2]])
    else:
        r = frozenset()
        for x in t[1:]:
            if isinstance(x, tuple):
                if x and isinstance(x[0], str):
                    r = r | deps(x)
                else:
                    for y in x:
                        if isinstance(y, tuple):
                            r = r | deps(y)
    _deps_cache[id(t)] = (t, r)  # keeps t alive, so its id is not reused while cached
    return r


def leaves(t, tag, acc=None):
    if acc is None:
        acc = set()
    if not isinstance(t, tuple) or not t:
        return acc
    if t[0] == tag:
        acc.add(t)
        return acc
    if t[0] == 'alias':
        for c, v in t[2]:
            leaves(v, tag, acc)
        leaves(t[3], tag, acc)
        return acc
    for x in t[1:]:
        if isinstance(x, (tuple, frozenset)):
            if isinstance(x, tuple) and x and isinstance(x[0], str):
                leaves(x, tag, acc)
            else:
                for y in x:
                    leaves(y, tag, acc)
    return acc


def mk_phi(alts, cond):
    flat = set()
    cd = set(cond)
    for a in alts:
        if isinstance(a, tuple) and a and a[0] == 'phi':
            flat |= set(a[1])
            cd |= set(a[2])
        else:
            flat.add(a)
    if len(flat) == 1:
        (only,) = flat
        return only  # same value on every path: the condition does not matter
    return ('phi', frozenset(flat), frozenset(cd))


BIN = {
    '+': lambda a, b: a + b, '-': lambda a, b: a - b, '*': lambda a, b: a * b,
    '/': lambda a, b: a // b if b else 0, '%': lambda a, b: a % b if b else 0,
    '**': lambda a, b: pow(a, b, 1 << 256), '&': lambda a, b: a & b, '|': lambda a, b: a | b,
    '^': lambda a, b: a ^ b, '<<': lambda a, b: (a << b) if b < 256 else 0, '>>': lambda a, b: a >> b if b < 256 else 0,
    '==': lambda a, b: int(a == b), '!=': lambda a, b: int(a != b), '<': lambda a, b: int(a < b),
    '>': lambda a, b: int(a > b), '<=': lambda a, b: int(a <= b), '>=': lambda a, b: int(a >= b),
    '&&': lambda a, b: int(bool(a) and bool(b)), '||': lambda a, b: int(bool(a) or bool(b)),
}


COMMUTATIVE = ('+', '*', '&', '|', '^', '==', '!=')


def mk_op(sym, a, b):
    if is_k(a) and is_k(b) and sym in BIN:
        return K(BIN[sym](a[1], b[1]))
    if sym in COMMUTATIVE and is_k(a) and not is_k(b):
        a, b = b, a
    if sym in ('<<', '>>') and is_k(b) and b[1] >= 256:
        return K(0)
    if sym == '+':
        if is_k(b) and b[1] == 0:
            return a
        if is_k(a) and a[1] == 0:
            return b
        # (x + k1) + k2
        if is_k(b) and isinstance(a, tuple) and a[0] == 'op' and a[1] == '+' and is_k(a[3]):
            return mk_op('+', a[2], K(a[3][1] + b[1]))
    if sym == '-' and is_k(b) and b[1] == 0:
        return a
    if sym in ('|', '^') and is_k(b) and b[1] == 0:
        return a
    if sym in ('|', '^') and is_k(a) and a[1] == 0:
        return b
    if sym == '&' and ((is_k(a) and a[1] == 0) or (is_k(b) and b[1] == 0)):
        return K(0)
    if sym == '&' and is_k(b) and b[1] == U256:
        return a
    if sym in ('<<', '>>') and is_k(b) and b[1] == 0:
        return a
    if sym == '*' and is_k(b) and b[1] == 1:
        return a
    return ('op', sym, a, b)


def mk_un(sym, a):
    if is_k(a):
        if sym == '~':
            return K(~a[1] & U256)
        if sym == '!':
            return K(int(not a[1]))
        if sym == '-':
            return K(-a[1])
    return ('op1', sym, a)


def expand_phi(t, limit=64):
    """All alternatives of a term with phis inside (cartesian), and the union of their
    conditions. Used for slots whose key was picked by a branch."""
    if not isinstance(t, tuple) or not t:
        return [t], frozenset()
    if t[0] == 'phi':
        out, cond = [], set(t[2])
        for a in sorted(t[1], key=repr):
            sub, c = expand_phi(a, limit)
            out += sub
            cond |= c
        return (out if len(out) <= limit else [t]), frozenset(cond)
    if t[0] == 'kec':
        parts = [expand_phi(x, limit) for x in t[1]]
        combos = [()]
        cond = set()
        for alts, c in parts:
            cond |= c
            combos = [cb + (a,) for cb in combos for a in alts]
            if len(combos) > limit:
                return [t], frozenset()
        return [('kec', cb) for cb in combos], frozenset(cond)
    if t[0] == 'op':
        la, ca = expand_phi(t[2], limit)
        lb, cb = expand_phi(t[3], limit)
        if len(la) * len(lb) > limit:
            return [t], frozenset()
        return [mk_op(t[1], a, b) for a in la for b in lb], ca | cb
    return [t], frozenset()


MASK256 = (1 << 256) - 1


def seg_word(segs, a):
    """The 32-byte word at byte address a from memory segments [(offset, term, width)] in write
    order (term right-aligned in `width` bytes). Bytes no segment covers are unknown."""
    covered = 0  # bit mask (over the word) of bytes already taken by later segments
    parts = []
    for (o, v, w) in reversed(segs):
        lo, hi = max(o, a), min(o + w, a + 32)
        if lo >= hi:
            continue
        # bytes [lo, hi) of the word, as a mask over the 256-bit word (byte 0 = most significant)
        m = 0
        for x in range(lo, hi):
            m |= 0xff << (8 * (31 - (x - a)))
        m &= ~covered & MASK256
        if not m:
            continue
        V = mk_op('<<', v, K(8 * (32 - w))) if w != 32 else v  # left-align in 32 bytes
        c = mk_op('>>', V, K(8 * (o - a))) if o > a else (mk_op('<<', V, K(8 * (a - o))) if o < a else V)
        parts.append((m, c if m == MASK256 else mk_op('&', c, K(m))))
        covered |= m
        if covered == MASK256:
            break
    if covered != MASK256:
        return None
    out = None
    for _m, c in sorted(parts, key=lambda mc: -mc[0]):  # by byte position: same term whatever the write order
        out = c if out is None else mk_op('|', out, c)
    return out


def kec_of(words, length):
    """keccak over `length` bytes laid out as 32-byte word terms."""
    if length % 32 == 0:
        return ('kec', tuple(words))
    return ('kecb', tuple(words), length)


def packed_words(parts):
    """abi.encodePacked of [(term, width)] as (word terms, length)."""
    segs, o = [], 0
    for v, w in parts:
        segs.append((o, v, w))
        o += w
    words = []
    for a in range(0, o, 32):
        if a + 32 > o:  # last partial word: pad with zero bytes
            segs2 = segs + [(o, K(0), a + 32 - o)]
            words.append(seg_word(segs2, a))
        else:
            words.append(seg_word(segs, a))
    return words, o


def packed_width(t, v):
    """Bytes abi.encodePacked uses for a value of type t (None: not static / unknown)."""
    if isinstance(v, tuple) and v[:1] == ('str',):
        return len(v[1].encode())
    if isinstance(t, ElementaryType):
        n = t.name
        if n == 'address' or n == 'address payable':
            return 20
        if n == 'bool':
            return 1
        if n.startswith('uint') or n.startswith('int'):
            bits = n.lstrip('uint') or '256'
            return int(bits) // 8
        if n == 'bytes32':
            return 32  # shorter bytesN are left-aligned values: not modelled (unknown)
    if isinstance(t, UserDefinedType) and isinstance(t.type, Contract):
        return 20
    if isinstance(t, UserDefinedType) and isinstance(t.type, Enum):
        return 1
    return None


def may_alias(a, b):
    """Can slot terms a and b denote the same slot for some value of the test arguments?"""
    if a == b:
        return True
    if not (isinstance(a, tuple) and isinstance(b, tuple) and a and b):
        return False
    ta, tb = a[0], b[0]
    if ta == 'phi':
        return any(may_alias(x, b) for x in a[1])
    if tb == 'phi':
        return any(may_alias(a, x) for x in b[1])
    if ta == 'k' and tb == 'k':
        return a[1] == b[1]
    fixed = ('k', 'this', 'tv')
    if ta in fixed and tb in fixed:
        return False  # distinct fixed addresses / numbers
    if ta == 'kec' and tb == 'kec':
        return len(a[1]) == len(b[1]) and all(may_alias(x, y) for x, y in zip(a[1], b[1]))
    if ta == 'kecb' and tb == 'kecb':
        return a[2] == b[2] and len(a[1]) == len(b[1]) and all(may_alias(x, y) for x, y in zip(a[1], b[1]))
    if ta == 'kecb' or tb == 'kecb':
        other = b if ta == 'kecb' else a
        return other[0] not in ('k', 'kec', 'kecb')
    if ta == 'kec' or tb == 'kec':
        # keccak against a plain number: only a hash collision (hevm may still report one, H3)
        other = b if ta == 'kec' else a
        return other[0] not in ('k', 'kec')
    if ta == 'op' and tb == 'op' and a[1] == '+' and b[1] == '+':
        if a[2] == b[2]:
            return may_alias(a[3], b[3])
        return may_alias(a[2], b[2]) and may_alias(a[3], b[3])
    # a symbolic leaf (argument, unknown, setUp value used as key) may equal anything
    symbolic = ('p', 'u', 'stf', 'st', 'op', 'op1', 'fld', 'alias', 'env')
    return ta in symbolic or tb in symbolic


def field_of(t, off, size):
    """Bytes [off, off+size) (counted from the right) of word term t."""
    if off == 0 and size == 32:
        return t
    mask = (1 << (8 * size)) - 1
    if is_k(t):
        return K((t[1] >> (8 * off)) & mask)
    tag = t[0] if isinstance(t, tuple) and t else None
    if tag == 'st':
        return ('stf', t[1], t[2], off, size)
    if tag == 'stf':
        o2, s2 = t[3], t[4]
        if o2 == 0 and s2 == 32:
            return ('stf', t[1], t[2], off, size)
        if off >= o2 and off + size <= o2 + s2:
            return ('stf', t[1], t[2], off, size)
        return ('fld', t, off, size)
    if tag == 'ins':
        _, w, o2, s2, v = t
        if off == o2 and size == s2:
            return v
        if off >= o2 and off + size <= o2 + s2:
            return field_of(v, off - o2, size)
        if off + size <= o2 or off >= o2 + s2:
            return field_of(w, off, size)
        return ('fld', t, off, size)
    if tag == 'phi':
        return mk_phi([field_of(a, off, size) for a in t[1]], t[2])
    if tag == 'alias':
        init = field_of(t[3], off, size)
        if isinstance(init, tuple) and init[:1] == ('st',):
            init = ('stf', init[1], init[2], 0, 32)
        return ('alias', t[1], tuple((c, field_of(v, off, size)) for c, v in t[2]), init)
    if tag == 'op':
        sym, a, b = t[1], t[2], t[3]
        if sym in ('|', '^'):
            fa, fb = field_of(a, off, size), field_of(b, off, size)
            if is_k(fa) and fa[1] == 0:
                return fb
            if is_k(fb) and fb[1] == 0:
                return fa
            return ('op', sym, fa, fb)
        if sym == '&' and (is_k(a) or is_k(b)):
            m, x = (a, b) if is_k(a) else (b, a)
            fm = (m[1] >> (8 * off)) & mask
            if fm == mask:
                return field_of(x, off, size)
            if fm == 0:
                return K(0)
        if sym == '<<' and is_k(b) and b[1] % 8 == 0:
            sh = b[1] // 8
            if off + size <= sh:
                return K(0)
            if off >= sh:
                return field_of(a, off - sh, size)
        if sym == '>>' and is_k(b) and b[1] % 8 == 0:
            sh = b[1] // 8
            if off + sh >= 32:
                return K(0)
            if off + size + sh <= 32:
                return field_of(a, off + sh, size)
    return ('fld', t, off, size)


# ---------------------------------------------------------------- pretty printing
class Namer:
    def __init__(self):
        self.slotnames = {}  # (contract_name, slot) -> [(off, size, name, type)]
        self.owner_types = {}  # owner term -> contract name
        self.mapping_bases = {}  # (contract_name, slot) -> var name
        self.const_names = {}  # value -> name of a test constant (ALICE, ...)
        self.abs_slots = {}  # slot number -> [(off, size, name, type)]: fixed-slot (ERC-7201) struct fields

    def owner(self, o):
        return pretty(o, self)

    def var_at(self, cname, slot, off, size):
        for (o2, s2, name, _t) in self.slotnames.get((cname, slot), []):
            if o2 == off and (size is None or s2 == size):
                return name
        for (o2, s2, name, _t) in self.slotnames.get((cname, slot), []):
            if o2 <= off < o2 + s2:
                return name
        for (o2, s2, name, _t) in self.abs_slots.get(slot, []):
            if o2 == off and (size is None or s2 == size):
                return name
        for (o2, s2, name, _t) in self.abs_slots.get(slot, []):
            if o2 <= off < o2 + s2:
                return name
        return None


def pretty(t, nm=None, depth=0):
    if depth > 12:
        return '…'
    if not isinstance(t, tuple) or not t:
        return str(t)
    tag = t[0]
    if tag == 'k':
        v = t[1]
        if v == U256:
            return 'MAX'
        if nm is not None and v > 255 and v in nm.const_names:
            return nm.const_names[v]
        return hex(v) if v > 0xffffffff else str(v)
    if tag == 'p':
        return t[1]
    if tag == 'this':
        return 'address(this)'
    if tag == 'tv':
        return t[1]
    if tag == 'env':
        return t[1] + '@setUp'
    if tag == 'u':
        return '?' + t[1]
    if tag == 'str':
        return '"%s"' % t[1]
    if tag == 'imm':
        return '%s.%s(immutable)' % (t[1], t[2])
    if tag == 'kec':
        return 'keccak(%s)' % ', '.join(pretty(x, nm, depth + 1) for x in t[1])
    if tag == 'kecb':
        return 'keccak%d(%s)' % (t[2], ', '.join(pretty(x, nm, depth + 1) for x in t[1]))
    if tag == 'packed':
        return 'packed%d(%s)' % (t[2], ', '.join(pretty(x, nm, depth + 1) for x in t[1]))
    if tag == 'op':
        return '(%s %s %s)' % (pretty(t[2], nm, depth + 1), t[1], pretty(t[3], nm, depth + 1))
    if tag == 'op1':
        return '%s%s' % (t[1], pretty(t[2], nm, depth + 1))
    if tag == 'phi':
        alts = sorted(pretty(a, nm, depth + 1) for a in t[1])
        c = ','.join(sorted(t[2]))
        return 'phi[%s](%s)' % (c, ' | '.join(alts))
    if tag in ('stf', 'st'):
        return 'setUp:%s' % slot_name(t[1], t[2], t[3] if tag == 'stf' else 0, t[4] if tag == 'stf' else 32, nm)
    if tag == 'alias':
        return 'alias(written: %s; else %s)' % (
            ', '.join('%s=%s' % (pretty(c, nm, depth + 1), pretty(v, nm, depth + 1)) for c, v in t[2]),
            pretty(t[3], nm, depth + 1))
    if tag == 'ins':
        return 'ins(%s,@%d:%d=%s)' % (pretty(t[1], nm, depth + 1), t[2], t[3], pretty(t[4], nm, depth + 1))
    if tag == 'fld':
        return '%s[@%d:%d]' % (pretty(t[1], nm, depth + 1), t[2], t[3])
    if tag == 'struct':
        return '{%s}' % ', '.join('%s:%s' % (n, pretty(v, nm, depth + 1)) for n, v in t[1])
    if tag == 'arr':
        return '[%s]' % ', '.join(pretty(v, nm, depth + 1) for v in t[1])
    if tag == 'fn':
        return '%s.%s' % (t[1], t[2].name)
    if tag == 'owner':
        return pretty(t[1], nm, depth + 1)
    return repr(t)[:80]


def slot_name(owner, slot, off, size, nm):
    """Human name of a slot term: balanceOf[from], allowance[from][spender], arr[i]."""
    cname = nm.owner_types.get(owner) if nm else None

    def go(s):
        if is_k(s):
            if nm is not None:
                n = nm.var_at(cname, s[1], off if off is not None else 0, None)
                if n:
                    return n
            return 'slot %s' % pretty(s, nm)
        if s[0] == 'kec' and len(s[1]) == 2 and (is_k(s[1][1]) or s[1][1][0] in ('kec', 'op')):
            return '%s[%s]' % (go(s[1][1]), pretty(s[1][0], nm))
        if s[0] in ('kec', 'kecb'):
            return pretty(s, nm)
        if s[0] == 'kec' and len(s[1]) == 1:
            return '%s.data' % go(s[1][0])
        if s[0] == 'op' and s[1] == '+':
            base = s[2]
            if base[0] == 'kec' and len(base[1]) == 1:
                return '%s[%s]' % (go(base[1][0]), pretty(s[3], nm))
            return '%s+%s' % (go(base), pretty(s[3], nm))
        return pretty(s, nm)

    name = go(slot)
    if is_k(slot) and nm is not None:
        # packed field: name the exact field
        n = nm.var_at(cname, slot[1], off, size)
        if n:
            name = n
    elif off not in (0, None) or size not in (32, None):
        name += '@%d:%d' % (off, size)
    return name


# ---------------------------------------------------------------- results
class Read:
    __slots__ = ('ctx', 'owner', 'slot', 'off', 'size', 'value', 'where', 'what', 'writers')

    def __init__(self, **kw):
        for k, v in kw.items():
            setattr(self, k, v)


class Limit(Exception):
    pass


# ---------------------------------------------------------------- interpreter
class State:
    __slots__ = ('env', 'storage', 'writers', 'pc', 'prank', 'sticky_prank', 'block', 'balances')

    def __init__(self):
        self.env = {}  # var id -> term (locals/temps/refs values)
        self.storage = {}  # (owner, slot) -> word term
        self.writers = {}  # (owner, slot) -> frozenset of writer labels
        self.pc = frozenset()  # deps of symbolic conditions on this path
        self.prank = None
        self.sticky_prank = None
        self.block = {}  # env var name -> term
        self.balances = {}

    def copy(self):
        s = State()
        s.env = dict(self.env)
        s.storage = dict(self.storage)
        s.writers = dict(self.writers)
        s.pc = self.pc
        s.prank = self.prank
        s.sticky_prank = self.sticky_prank
        s.block = dict(self.block)
        s.balances = dict(self.balances)
        return s


def join_states(states, conds):
    if len(states) == 1:
        return states[0]
    out = State()
    keys = set().union(*[s.env.keys() for s in states])
    for k in keys:
        vals = [s.env.get(k, ('u', 'undef', frozenset())) for s in states]
        out.env[k] = vals[0] if all(v == vals[0] for v in vals) else mk_phi(vals, conds)
    skeys = set().union(*[s.storage.keys() for s in states])
    for k in skeys:
        vals = [s.storage.get(k, ('st', k[0], k[1])) for s in states]
        out.storage[k] = vals[0] if all(v == vals[0] for v in vals) else mk_phi(vals, conds)
        out.writers[k] = frozenset().union(*[s.writers.get(k, frozenset()) for s in states])
    bkeys = set().union(*[s.block.keys() for s in states])
    for k in bkeys:
        vals = [s.block.get(k, ('env', k)) for s in states]
        out.block[k] = vals[0] if all(v == vals[0] for v in vals) else mk_phi(vals, conds)
    bal = set().union(*[s.balances.keys() for s in states])
    for k in bal:
        vals = [s.balances.get(k, ('env', 'balance')) for s in states]
        out.balances[k] = vals[0] if all(v == vals[0] for v in vals) else mk_phi(vals, conds)
    out.pc = frozenset().union(*[s.pc for s in states])
    out.prank = states[0].prank if all(s.prank == states[0].prank for s in states) else mk_phi([s.prank for s in states], conds)
    out.sticky_prank = states[0].sticky_prank if all(s.sticky_prank == states[0].sticky_prank for s in states) else mk_phi([s.sticky_prank for s in states], conds)
    return out


class Frame:
    """One function activation: which contract instance (owner) it runs on, who called."""

    def __init__(self, fn, owner, sender, value, side, contract, label):
        self.fn = fn
        self.owner = owner  # term of the address whose storage `this` refers to
        self.sender = sender
        self.value = value
        self.side = side  # 'test' or 'target'
        self.contract = contract  # slither Contract the code runs as
        self.label = label
        self.refs = {}  # ReferenceVariable name -> ('sto', owner, slot, off, size, type) | ('mem', base, path) | ('val', term)
        self.entry = None  # the external function this call entered through, and its arguments
        self.entry_args = None


class Analyzer:
    def __init__(self, sl, max_ops=400000, max_depth=24, loop_unroll=300, time_limit=120.0, mem_limit_mb=3072):
        self.sl = sl
        self.mem_limit = mem_limit_mb << 20
        self.mem_ceiling = float('inf')
        self.max_ops = max_ops
        self.time_limit = time_limit
        self.deadline = None
        self.max_depth = max_depth
        self.loop_unroll = loop_unroll
        self.nm = Namer()
        self.layouts = {}
        self.postdom_cache = {}

    # ---------------- storage layout
    def struct_layout(self, st):
        """member name -> (slot offset, byte offset, size, type) inside a struct."""
        out = {}
        slot, off = 0, 0
        for m in st.elems_ordered:
            size, full = m.type.storage_size
            if full or off + size > 32:
                if off:
                    slot += 1
                    off = 0
            out[m.name] = (slot, off, size, m.type)
            if full:
                slot += (size + 31) // 32
                off = 0
            else:
                off += size
        return out

    def layout(self, contract):
        """Persistent storage layout, computed with the same rule as
        slither CompilationUnit._compute_storage_layout (which only fills it for
        most-derived contracts, so it is missing for a contract a test inherits)."""
        if contract.name in self.layouts:
            return self.layouts[contract.name]
        lay = {}
        slot = contract.custom_storage_layout or 0
        offset = 0
        for v in contract.storage_variables_ordered:
            if not v.is_stored:
                continue
            size, new_slot = v.type.storage_size
            if new_slot:
                if offset > 0:
                    slot += 1
                    offset = 0
            elif size + offset > 32:
                slot += 1
                offset = 0
            lay[v.name] = (slot, offset, min(size, 32), v.type)
            self.nm.slotnames.setdefault((contract.name, slot), []).append((offset, min(size, 32), v.name, str(v.type)))
            if new_slot:
                slot += -(-size // 32)
            else:
                offset += size
        self.layouts[contract.name] = lay
        return lay

    # ---------------- postdominators
    def ipdom(self, fn):
        key = id(fn)
        if key in self.postdom_cache:
            return self.postdom_cache[key]
        nodes = list(fn.nodes)
        EXIT = -1
        succ = {n.node_id: [s.node_id for s in n.sons] or [EXIT] for n in nodes}
        for n in nodes:
            if n.type in (NodeType.RETURN, NodeType.THROW):
                succ[n.node_id] = [EXIT]
        ids = [n.node_id for n in nodes]
        allset = set(ids) | {EXIT}
        pd = {i: set(allset) for i in ids}
        pd[EXIT] = {EXIT}
        changed = True
        while changed:
            changed = False
            for i in ids:
                ss = [pd[s] for s in succ[i] if s in pd]
                new = set.intersection(*ss) if ss else set()
                new = new | {i}
                if new != pd[i]:
                    pd[i] = new
                    changed = True
        ip = {}
        for i in ids:
            strict = pd[i] - {i}
            # immediate: the strict postdominator that every other strict postdominator postdominates
            cand = None
            for c in strict:
                if all(c == o or c not in pd.get(o, {o}) for o in strict) and all(o in pd.get(c, set()) or o == c for o in strict):
                    cand = c
                    break
            if cand is None:
                # pick the closest: the one whose postdominator set is largest
                cand = max(strict, key=lambda c: len(pd.get(c, ())), default=EXIT)
            ip[i] = cand
        byid = {n.node_id: n for n in nodes}
        self.postdom_cache[key] = (ip, byid)
        return ip, byid

    # ---------------- constants
    def fold_constant(self, var):
        try:
            from slither.visitors.expression.constants_folding import ConstantFolding
            lit = ConstantFolding(var.expression, var.type).result()
            v = lit.value
            if isinstance(v, bool):
                return K(int(v))
            if isinstance(v, str):
                if v.startswith('0x'):
                    return K(int(v, 16))
                try:
                    return K(int(v))
                except ValueError:
                    return ('u', 'str:' + v[:20], frozenset())
            return K(int(v))
        except Exception:
            return ('u', 'const ' + var.name, frozenset())

    # ---------------- entry: one test function
    def analyze_test(self, test_contract, fn):
        self.ops = 0
        self.reads = []
        self.env_reads = []
        self.calls = []
        self.notes = []
        self.unresolved = []
        self.stores = []
        self.writes = []
        self.pins = []
        self.test_contract = test_contract
        self.bindings = BINDINGS.get(test_contract.name, {})
        for v in test_contract.state_variables:
            if v.is_constant:
                t = self.fold_constant(v)
                if is_k(t) and t[1] > 255:
                    self.nm.const_names.setdefault(t[1], v.name)
        for val, name in self.global_slot_consts().items():
            self.nm.const_names.setdefault(val, name)
        st = State()
        frame = Frame(fn, ('this',), ('env', 'msg.sender'), K(0), 'test', test_contract, fn.name)
        for p in fn.parameters:
            st.env[self.vid(frame, p)] = self.param_term(p, p.name)
        try:
            self.deadline = time.time() + self.time_limit
            self.mem_ceiling = rss_bytes() + self.mem_limit
            _deps_cache.clear()
            self.widening = 0
            self.run_function(frame, st, depth=0)
            complete = True
        except Limit as e:
            complete = False
            self.notes.append('analysis stopped: %s (results are a lower bound)' % e)
        except RecursionError:
            complete = False
            self.notes.append('analysis stopped: nesting too deep (results are a lower bound)')
        return complete

    def param_term(self, p, path):
        t = p.type
        if isinstance(t, UserDefinedType) and isinstance(t.type, Structure):
            return ('struct', tuple((m.name, self.param_term(m, path + '.' + m.name)) for m in t.type.elems_ordered))
        return ('p', path)

    # ---------------- variable ids
    def vid(self, frame, v):
        return (id(frame), v.name if not isinstance(v, LocalVariable) else 'L:' + v.name + ':' + str(id(v)))

    # ---------------- run a function body
    def run_function(self, frame, st, depth):
        """Run fn on state st (mutated paths collected). Returns (joined state, return term)."""
        if depth > self.max_depth:
            raise Limit('call depth > %d at %s' % (self.max_depth, frame.fn.canonical_name))
        fn = frame.fn
        if not fn.nodes:
            return st, ('u', 'no body ' + fn.canonical_name, frozenset())
        entry = fn.entry_point
        # the callee's branches are tracked from an empty path condition: a return value then
        # depends on every condition branched on inside, even one the caller also branched on
        saved_pc = st.pc
        st.pc = frozenset()
        results = self.exec_from(frame, entry, st, stops=frozenset(), depth=depth, loops=())
        rets = [(s, r) for (kind, node, s, r) in results if kind in ('ret', 'end')]
        if not rets:
            rets = [(s, None) for (kind, node, s, r) in results]
        conds = frozenset().union(*[s.pc for s, _ in rets]) if rets else frozenset()
        st.pc = saved_pc  # (st may be one of the returned states: read their pc first)
        if not rets:
            return st, None
        outst = join_states([s for s, _ in rets], conds)
        outst.pc = saved_pc
        rvals = [r for _, r in rets if r is not None]
        rv = None
        if rvals:
            if all(isinstance(r, list) for r in rvals):
                n = max(len(r) for r in rvals)
                rv = [mk_phi([r[i] if i < len(r) else ('u', 'ret', frozenset()) for r in rvals], conds) for i in range(n)]
            else:
                rv = mk_phi([r if not isinstance(r, list) else (r[0] if r else ('u', 'ret', frozenset())) for r in rvals], conds)
        return outst, rv

    def exec_from(self, frame, node, st, stops, depth, loops):
        """Execute from node until a node in stops, a return, or the end.
        Returns list of (kind, node, state, retval) with kind in stop|ret|end|back."""
        out = []
        while True:
            if node is None:
                out.append(('end', None, st, None))
                return out
            if node in stops:
                out.append(('stop', node, st, None))
                return out
            for lp in loops:
                if lp is node:
                    out.append(('back', node, st, None))
                    return out
            # execute the IR of this node
            ret = self.exec_node(frame, node, st, depth)
            if ret is not None and ret[0] == 'ret':
                out.append(('ret', node, st, ret[1]))
                return out
            if ret is not None and ret[0] == 'dead':
                return out  # revert/assume(false)/require(false): path ends, reads already counted
            if node.type == NodeType.RETURN or node.type == NodeType.THROW:
                out.append(('ret', node, st, None) if node.type == NodeType.RETURN else ('end', node, st, None))
                return out
            if node.type in (NodeType.IF, NodeType.IFLOOP):
                cond = self.cond_term(frame, node, st)
                t, f = node.son_true, node.son_false
                if node.type == NodeType.IFLOOP:
                    res = self.exec_loop(frame, node, st, cond, stops, depth, loops)
                    return out + res
                if is_k(cond):
                    node = t if cond[1] else f
                    continue
                ip, byid = self.ipdom(frame.fn)
                j = byid.get(ip.get(node.node_id))
                sub_stops = stops | ({j} if j is not None else set())
                cd = deps(cond)
                branches = []
                for son in (t, f):
                    s2 = st.copy()
                    s2.pc = st.pc | cd
                    branches += self.exec_from(frame, son, s2, sub_stops, depth, loops)
                at_j = [b for b in branches if b[0] == 'stop' and b[1] is j]
                rest = [b for b in branches if not (b[0] == 'stop' and b[1] is j)]
                out += rest
                if not at_j:
                    return out
                st = join_states([b[2] for b in at_j], cd)
                st.pc = frozenset().union(*[b[2].pc for b in at_j]) - cd | (at_j[0][2].pc & st.pc)
                st.pc = frozenset(st.pc)
                node = j
                continue
            sons = node.sons
            if not sons:
                out.append(('end', node, st, None))
                return out
            node = sons[0]

    def exec_loop(self, frame, head, st, cond, stops, depth, loops):
        if self.deadline is not None and time.time() > self.deadline:
            raise Limit('more than %.0f s of analysis' % self.time_limit)
        """IFLOOP: unroll while the condition is constant; otherwise widen once."""
        out = []
        count = 0
        while is_k(cond) and count < self.loop_unroll:
            if not cond[1]:
                return self.exec_from(frame, head.son_false, st, stops, depth, loops)
            res = self.exec_from(frame, head.son_true, st, stops, depth, loops + (head,))
            back = [r for r in res if r[0] == 'back' and r[1] is head]
            out += [r for r in res if not (r[0] == 'back' and r[1] is head)]
            if not back:
                return out
            st = join_states([b[2] for b in back], frozenset()) if len(back) > 1 else back[0][2]
            # re-evaluate the condition at the head (head IR computes it)
            self.exec_node(frame, head, st, depth)
            cond = self.cond_term(frame, head, st)
            count += 1
        # symbolic condition: widen everything the body can change, run the body once
        cd = deps(cond)
        body_nodes = self.loop_body(head)
        changed = set()
        for n in body_nodes:
            for ir in n.irs:
                lv = getattr(ir, 'lvalue', None)
                if lv is not None and not isinstance(lv, (ReferenceVariable,)):
                    changed.add(self.vid(frame, lv))
        w = st.copy()
        for k in changed:
            if k in w.env:
                w.env[k] = ('u', 'loop@%s:%s' % (frame.fn.name, k[1].split(':')[1] if k[1].startswith('L:') else k[1]),
                            deps(w.env[k]) | cd)
        w.pc = st.pc | cd
        # first pass to learn the storage the body writes, then widen those words too. Inside
        # another widened loop the probe is skipped (it doubles the work per nesting level):
        # reads in the inner body then see the value from before the loop (flags, never hides).
        if getattr(self, 'widening', 0) >= 1:
            self.notes.append('%s: nested symbolic loop at %s: storage written by its body not widened' % (frame.label, self.where_node(head)))
            res = []
        else:
            self.widening = getattr(self, 'widening', 0) + 1
            try:
                probe = w.copy()
                res = self.exec_from(frame, head.son_true, probe, stops, depth, loops + (head,))
            finally:
                self.widening -= 1
        for r in res:
            for k, v in r[2].storage.items():
                if w.storage.get(k) != v:
                    w.storage[k] = mk_phi([w.storage.get(k, ('st', k[0], k[1])), v], cd)
                    w.writers[k] = w.writers.get(k, frozenset()) | r[2].writers.get(k, frozenset())
            for k, v in r[2].env.items():
                if k in changed and w.env.get(k) != v:
                    w.env[k] = mk_phi([w.env.get(k, v), v], cd)
        self.widening = getattr(self, 'widening', 0) + 1
        try:
            res = self.exec_from(frame, head.son_true, w.copy(), stops, depth, loops + (head,))
        finally:
            self.widening -= 1
        back = [r[2] for r in res if r[0] == 'back' and r[1] is head]
        out += [r for r in res if not (r[0] == 'back' and r[1] is head)]
        ex = join_states([w] + back, cd) if back else w
        ex.pc = st.pc
        return out + self.exec_from(frame, head.son_false, ex, stops, depth, loops)

    def where_node(self, node):
        try:
            sm = node.source_mapping
            return '%s:%s' % (sm.filename.short, sm.lines[0] if sm.lines else '?')
        except Exception:
            return '?'

    def loop_body(self, head):
        seen, todo = set(), [head.son_true]
        while todo:
            n = todo.pop()
            if n is None or n is head or n.node_id in seen:
                continue
            seen.add(n.node_id)
            todo += list(n.sons)
        return [n for n in head.function.nodes if n.node_id in seen]

    def cond_term(self, frame, node, st):
        for ir in node.irs:
            if isinstance(ir, Condition):
                return self.val(frame, ir.value, st, ir)
        return ('u', 'cond', frozenset())

    # ---------------- values
    def val(self, frame, v, st, ir=None):
        if isinstance(v, Constant):
            x = v.value
            if isinstance(x, bool):
                return K(int(x))
            if isinstance(x, int):
                return K(x)
            if isinstance(x, str):
                return ('str', x[:40])
            return ('u', 'const', frozenset())
        if isinstance(v, ReferenceVariable):
            ref = frame.refs.get(v.name)
            if ref is None:
                return ('u', 'ref ' + v.name, frozenset())
            kind = ref[0]
            if kind == 'val':
                return ref[1]
            if kind == 'sto':
                return self.sload(frame, st, ref, ir)
            if kind == 'mem':
                return self.mem_get(frame, st, ref)
            if kind == 'len':
                return self.sload(frame, st, ('sto', ref[1], ref[2], 0, 32, ElementaryType('uint256')), ir, what='length')
            return ('u', 'ref', frozenset())
        if isinstance(v, StateVariable):
            return self.state_var_value(frame, v, st, ir)
        if isinstance(v, SolidityVariableComposed) or isinstance(v, SolidityVariable):
            return self.solvar(frame, v, st, ir)
        if isinstance(v, Contract):
            return ('contract', v.name)
        if isinstance(v, Function):
            return ('fn', v.contract.name if hasattr(v, 'contract') else '', v)
        if isinstance(v, Enum):
            return ('u', 'enum', frozenset())
        key = self.vid(frame, v)
        if key in st.env:
            return st.env[key]
        if isinstance(v, LocalVariable):
            t = v.type
            if isinstance(t, UserDefinedType) and isinstance(t.type, Structure) and v.location == 'storage':
                return ('u', 'uninit storage ptr', frozenset())
            return K(0)  # uninitialised local
        return ('u', 'var ' + str(v), frozenset())

    def solvar(self, frame, v, st, ir):
        n = v.name
        if n in ('msg.sender',):
            return frame.sender
        if n == 'msg.value':
            return frame.value
        if n == 'this':
            return frame.owner
        if n in ('block.timestamp', 'now', 'block.number', 'block.chainid', 'tx.origin', 'block.basefee',
                 'block.prevrandao', 'block.difficulty', 'block.coinbase', 'tx.gasprice', 'block.gaslimit',
                 'block.blobbasefee'):
            nn = 'block.timestamp' if n == 'now' else n
            t = st.block.get(nn, ('env', nn))
            if frame.side == 'target':
                self.env_reads.append((frame.label, nn, t, self.where(ir)))
            return t
        if n == 'msg.data':
            return ('u', 'msg.data', frozenset())
        if n == 'msg.sig':
            return ('u', 'msg.sig', frozenset())
        return ('u', n, frozenset())

    def state_var_value(self, frame, v, st, ir):
        if v.is_constant:
            return self.fold_constant(v)
        if getattr(v, 'is_immutable', False):
            if frame.side == 'target':
                self.reads.append(Read(ctx=frame.label, owner=frame.owner, slot=None, off=None, size=None,
                                       value=('imm', v.contract.name, v.name), where=self.where(ir),
                                       what=v.name, writers=frozenset()))
            return ('imm', v.contract.name, v.name)
        if frame.side == 'test':
            # the test contract's own storage: contract handles (c), actors; not symbolic input
            return self.tv(v.name)
        lay = self.layout(frame.contract)
        if v.name not in lay:
            self.unresolved.append('%s: state var %s has no layout in %s' % (frame.label, v.name, frame.contract.name))
            return ('u', 'nolayout ' + v.name, frozenset())
        slot, off, size, typ = lay[v.name]
        if isinstance(typ, (MappingType,)) or (isinstance(typ, ArrayType) and typ.is_dynamic) or \
                (isinstance(typ, UserDefinedType) and isinstance(typ.type, Structure)) or (isinstance(typ, ArrayType)):
            return ('slotref', frame.owner, K(slot), typ)
        return self.sload(frame, st, ('sto', frame.owner, K(slot), off, size, typ), ir, what=v.name)

    def sload(self, frame, st, ref, ir, what=None):
        _, owner, slot, off, size, typ = ref
        if isinstance(typ, (MappingType,)) or (isinstance(typ, UserDefinedType) and isinstance(typ.type, Structure)) or (isinstance(typ, ArrayType)):
            return ('slotref', owner, slot, typ)
        alts, cond = expand_phi(slot)
        vals = []
        for sl_ in alts:
            word = self.lookup_word(st, owner, sl_)
            pick = st.storage.get(('pick', owner, sl_))
            if len(alts) > 1 and isinstance(pick, tuple) and len(pick) == 3 and pick[0] == slot and pick[2] == word:
                # read through the same branch-picked key the test wrote: on the path that
                # reads this candidate slot, the write to it happened (no setUp fallback)
                word = pick[1]
            value = field_of(word, off, size)
            if isinstance(value, tuple) and value[:1] == ('st',):
                value = ('stf', value[1], value[2], 0, 32)
            vals.append(value)
            if frame.side == 'target':
                self.reads.append(Read(ctx=frame.label, owner=owner, slot=sl_, off=off, size=size, value=value,
                                       where=self.where(ir), what=what, writers=st.writers.get((owner, sl_), frozenset())))
        return mk_phi(vals, cond) if len(vals) > 1 else vals[0]

    def lookup_word(self, st, owner, slot):
        """Word at (owner, slot): an exact store if any; else every store whose slot MAY be
        the same slot (symbolic keys) joined with the setUp value (hevm resolves a read of a
        symbolic slot against every written slot, and falls back to the setUp value)."""
        if (owner, slot) in st.storage:
            return st.storage[(owner, slot)]
        init = ('st', owner, slot)
        cands = [(k[1], v) for k, v in st.storage.items() if k[0] == owner and may_alias(k[1], slot)]
        if not cands:
            return init
        return ('alias', slot, tuple(sorted(((c, v) for c, v in cands), key=repr)), init)

    def sstore(self, frame, st, ref, value, label):
        _, owner, slot, off, size, typ = ref
        if frame.side == 'target':
            kind = 'full'
            if isinstance(typ, ElementaryType) and typ.name in ('string', 'bytes'):
                kind = 'string'
            elif not (off == 0 and size == 32):
                kind = 'packed'
            self.writes.append((frame.label, owner, slot, off, size, kind))
            if kind == 'packed' and is_k(slot) and frame.contract is not None:
                # solc writes a packed field as load-mask-store: the other fields of the word
                # are read and written back, so they are reads of this call too
                for (o2, s2, n2, _t) in self.nm.slotnames.get((frame.contract.name, slot[1]), []):
                    if o2 != off:
                        self.sload(frame, st, ('sto', owner, slot, o2, s2, None), None, what='%s (kept by packed write)' % n2)
        alts, cond = expand_phi(slot)
        if len(alts) > 1:
            # slot picked by a branch: each candidate slot gets the value on its path only
            for sl_ in alts:
                key = (owner, sl_)
                old = st.storage.get(key, ('st', owner, sl_))
                new = value if (off == 0 and size == 32) else ('ins', old, off, size, value)
                st.storage[key] = mk_phi([new, old], cond)
                st.storage[('pick', owner, sl_)] = (slot, new, st.storage[key])
                st.writers[key] = st.writers.get(key, frozenset()) | frozenset([label])
            return
        key = (owner, slot)
        if off == 0 and size == 32:
            st.storage[key] = value
        else:
            word = st.storage.get(key, ('st', owner, slot))
            st.storage[key] = ('ins', word, off, size, value)
        st.writers[key] = frozenset([label])

    def mem_get(self, frame, st, ref):
        _, base, path = ref
        t = st.env.get(base, ('u', 'mem', frozenset()))
        for p in path:
            if isinstance(t, tuple) and t and t[0] == 'struct':
                t = dict(t[1]).get(p, ('u', 'member ' + str(p), frozenset()))
            elif isinstance(t, tuple) and t and t[0] == 'arr' and is_k(p) and p[1] < len(t[1]):
                t = t[1][p[1]]
            elif isinstance(t, tuple) and t and t[0] == 'p':
                t = ('p', '%s.%s' % (t[1], p if isinstance(p, str) else pretty(p)))
            else:
                t = ('u', 'mem.%s' % (p if isinstance(p, str) else pretty(p)), deps(t) | deps(p) if isinstance(p, tuple) else deps(t))
        return t

    def mem_set(self, frame, st, ref, value):
        _, base, path = ref

        def upd(t, path):
            if not path:
                return value
            p = path[0]
            if isinstance(t, tuple) and t and t[0] == 'struct':
                d = OrderedDict(t[1])
                d[p] = upd(d.get(p, K(0)), path[1:])
                return ('struct', tuple(d.items()))
            if isinstance(t, tuple) and t and t[0] == 'arr' and is_k(p) and p[1] < len(t[1]):
                l = list(t[1])
                l[p[1]] = upd(l[p[1]], path[1:])
                return ('arr', tuple(l))
            return ('u', 'memwrite', deps(t) | deps(value))
        st.env[base] = upd(st.env.get(base, ('struct', ())), list(path))

    def where(self, ir):
        try:
            n = ir.node
            sm = n.source_mapping
            return '%s:%d' % (os.path.relpath(sm.filename.absolute), sm.lines[0])
        except Exception:
            return '?'

    # ---------------- assign helpers
    def assign(self, frame, st, lv, value, ir, label=None):
        if lv is None:
            return
        if isinstance(lv, ReferenceVariable):
            ref = frame.refs.get(lv.name)
            if ref and ref[0] == 'sto':
                self.sstore(frame, st, ref, value, label or frame.label)
                return
            if ref and ref[0] == 'len':
                self.sstore(frame, st, ('sto', ref[1], ref[2], 0, 32, None), value, label or frame.label)
                return
            if ref and ref[0] == 'mem':
                self.mem_set(frame, st, ref, value)
                return
            frame.refs[lv.name] = ('val', value)
            return
        if isinstance(lv, StateVariable):
            if frame.side == 'test':
                return
            lay = self.layout(frame.contract)
            if lv.name in lay:
                slot, off, size, typ = lay[lv.name]
                self.sstore(frame, st, ('sto', frame.owner, K(slot), off, size, typ), value, label or frame.label)
            return
        st.env[self.vid(frame, lv)] = value

    def tv(self, name):
        """Owner term of a test state variable; variables holding the same address at runtime
        (from the probe bindings) share one term."""
        b = self.bindings.get(name) if self.bindings else None
        if b and b.get('alias_of'):
            name = b['alias_of']
        return ('tv', name)

    def contract_by_name(self, name):
        for c in self.sl.contracts:
            if c.name == name:
                return c
        return None

    def global_slot_consts(self):
        """Slot-like constants (>= 2**64) declared anywhere, as Contract.NAME; names ending in
        _SLOT / _SEED win. Computed once per Slither instance."""
        cache = getattr(self.sl, '_symcheck_slot_consts', None)
        if cache is not None:
            return cache
        cands = {}
        for c in self.sl.contracts:
            for v in c.state_variables_declared:
                if not v.is_constant:
                    continue
                try:
                    t = self.fold_constant(v)
                except Exception:
                    continue
                if is_k(t) and t[1] >= (1 << 64):
                    rank = 0 if v.name.endswith(('_SLOT', '_SEED', '_SLOT_SEED')) else 1
                    cands.setdefault(t[1], []).append((rank, len(v.name), '%s.%s' % (c.name, v.name)))
        cache = {val: sorted(ns)[0][2] for val, ns in cands.items()}
        self.sl._symcheck_slot_consts = cache
        return cache

    def name_namespace(self, base, struct, prefix=None):
        """Name the fields of a struct placed at a fixed slot (ERC-7201 namespace)."""
        if prefix is None:
            cont = getattr(struct, 'contract', None)
            prefix = cont.name if cont is not None else struct.name
        if base in self.nm.abs_slots:
            return
        for fname, (so, off, size, mt) in self.struct_layout(struct).items():
            s = base + so
            self.nm.abs_slots.setdefault(s, []).append((off, min(size, 32), '%s.%s' % (prefix, fname), mt))

    @staticmethod
    def is_pointer_type(t):
        return isinstance(t, (MappingType, ArrayType)) or (isinstance(t, UserDefinedType) and isinstance(t.type, Structure))

    def location_of(self, frame, v, st, ir):
        """A storage location (or memory path) for base variable v of an Index/Member."""
        if isinstance(v, ReferenceVariable):
            ref = frame.refs.get(v.name)
            if ref is None:
                return None
            if ref[0] in ('sto', 'mem', 'slotloc'):
                return ref
            if ref[0] == 'val':
                t = ref[1]
                if isinstance(t, tuple) and t and t[0] == 'slotref':
                    return ('slotloc', t[1], t[2], t[3])
                return ref
            return ref
        if isinstance(v, StateVariable) and frame.side == 'target' and not v.is_constant and not getattr(v, 'is_immutable', False):
            lay = self.layout(frame.contract)
            if v.name in lay:
                slot, off, size, typ = lay[v.name]
                if isinstance(typ, (MappingType, ArrayType)) or (isinstance(typ, UserDefinedType) and isinstance(typ.type, Structure)):
                    return ('slotloc', frame.owner, K(slot), typ)
                return ('sto', frame.owner, K(slot), off, size, typ)
        if isinstance(v, LocalVariable) or isinstance(v, TemporaryVariable):
            t = st.env.get(self.vid(frame, v))
            if isinstance(t, tuple) and t and t[0] == 'slotref':
                return ('slotloc', t[1], t[2], t[3])
            return ('mem', self.vid(frame, v), ())
        if isinstance(v, StateVariable) and frame.side == 'test':
            return ('val', self.tv(v.name))
        return None

    # ---------------- node execution
    def exec_node(self, frame, node, st, depth):
        if TRACE:
            print('TRACE %s%s | %s | %s' % ('  ' * min(depth, 20), frame.label[:50], node.type, str(node.expression)[:120] if node.expression else ''), file=sys.stderr)
        for ir in node.irs:
            if TRACE:
                print('TRACE %s    ir: %s' % ('  ' * min(depth, 20), str(ir)[:160]), file=sys.stderr)
            self.ops += 1
            if self.ops > self.max_ops:
                raise Limit('more than %d IR operations' % self.max_ops)
            if self.deadline is not None and (self.ops & 63) == 0:
                if time.time() > self.deadline:
                    raise Limit('more than %.0f s of analysis' % self.time_limit)
                if rss_bytes() > self.mem_ceiling:
                    raise Limit('more than %d MB of memory' % (self.mem_limit >> 20))
            r = self.exec_ir(frame, ir, st, depth)
            if r is not None:
                return r
        return None

    def exec_ir(self, frame, ir, st, depth):
        if isinstance(ir, Condition):
            return None
        if isinstance(ir, Assignment):
            v = self.val(frame, ir.rvalue, st, ir)
            # storage pointer assignment: Struct storage s = m[k]
            if isinstance(ir.rvalue, ReferenceVariable):
                ref = frame.refs.get(ir.rvalue.name)
                lt = ir.lvalue.type if hasattr(ir.lvalue, 'type') else None
                if ref and ref[0] in ('slotloc',) and isinstance(ir.lvalue, LocalVariable):
                    st.env[self.vid(frame, ir.lvalue)] = ('slotref', ref[1], ref[2], ref[3])
                    return None
            # Yul `p.slot := X` on a storage pointer (ERC-7201 `l.slot := STORAGE_SLOT`): Slither
            # lowers it to `p := X`. The pointer now addresses slot X of the current storage.
            lv = ir.lvalue
            if (isinstance(lv, LocalVariable) and getattr(lv, 'location', '') == 'storage' and self.is_pointer_type(lv.type)
                    and not (isinstance(v, tuple) and v and v[0] == 'slotref')):
                st.env[self.vid(frame, lv)] = ('slotref', frame.owner, v, lv.type)
                if is_k(v) and isinstance(lv.type, UserDefinedType) and isinstance(lv.type.type, Structure):
                    self.name_namespace(v[1], lv.type.type)
                return None
            self.assign(frame, st, ir.lvalue, v, ir)
            return None
        if isinstance(ir, Binary):
            a = self.val(frame, ir.variable_left, st, ir)
            b = self.val(frame, ir.variable_right, st, ir)
            self.assign(frame, st, ir.lvalue, mk_op(ir.type.value, a, b), ir)
            return None
        if isinstance(ir, Unary):
            a = self.val(frame, ir.rvalue, st, ir)
            self.assign(frame, st, ir.lvalue, mk_un(ir.type.value, a), ir)
            return None
        if isinstance(ir, TypeConversion):
            a = self.val(frame, ir.variable, st, ir)
            t = str(ir.type)
            if t.startswith('uint') and t != 'uint256' and is_k(a):
                bits = int(t[4:])
                a = K(a[1] & ((1 << bits) - 1))
            self.assign(frame, st, ir.lvalue, a, ir)
            return None
        if isinstance(ir, Index):
            return self.do_index(frame, ir, st)
        if isinstance(ir, Member):
            return self.do_member(frame, ir, st)
        if isinstance(ir, Length):
            loc = self.location_of(frame, ir.value, st, ir)
            if loc and loc[0] == 'slotloc':
                frame.refs[ir.lvalue.name] = ('len', loc[1], loc[2])
            elif loc and loc[0] == 'sto':
                frame.refs[ir.lvalue.name] = ('len', loc[1], loc[2])
            else:
                t = self.val(frame, ir.value, st, ir)
                if isinstance(t, tuple) and t and t[0] == 'arr':
                    frame.refs[ir.lvalue.name] = ('val', K(len(t[1])))
                else:
                    frame.refs[ir.lvalue.name] = ('val', ('u', 'len', deps(t)))
            return None
        if isinstance(ir, Unpack):
            t = self.val(frame, ir.tuple, st, ir)
            if isinstance(t, tuple) and t and t[0] == 'tuple':
                v = t[1][ir.index] if ir.index < len(t[1]) else ('u', 'unpack', frozenset())
            else:
                v = ('u', 'unpack', deps(t))
            self.assign(frame, st, ir.lvalue, v, ir)
            return None
        if isinstance(ir, NewStructure):
            args = [self.val(frame, a, st, ir) for a in ir.arguments]
            names = [m.name for m in ir.structure.elems_ordered]
            self.assign(frame, st, ir.lvalue, ('struct', tuple(zip(names, args))), ir)
            return None
        if isinstance(ir, InitArray):
            vals = [self.val(frame, a, st, ir) for a in ir.init_values]
            self.assign(frame, st, ir.lvalue, ('arr', tuple(vals)), ir)
            return None
        if isinstance(ir, NewArray):
            self.assign(frame, st, ir.lvalue, ('arr', ()), ir)
            return None
        if isinstance(ir, Delete):
            lv = ir.lvalue
            self.assign(frame, st, lv, K(0), ir)
            return None
        if isinstance(ir, Return):
            vals = [self.val(frame, v, st, ir) for v in ir.values]
            return ('ret', vals[0] if len(vals) == 1 else vals)
        if isinstance(ir, EventCall):
            return None
        if isinstance(ir, SolidityCall):
            return self.do_solidity_call(frame, ir, st, depth)
        if isinstance(ir, InternalCall):
            return self.do_internal_call(frame, ir, st, depth)
        if isinstance(ir, LibraryCall):
            return self.do_library_call(frame, ir, st, depth)
        if isinstance(ir, HighLevelCall):
            return self.do_high_call(frame, ir, st, depth)
        if isinstance(ir, LowLevelCall):
            return self.do_low_call(frame, ir, st, depth)
        if isinstance(ir, NewContract):
            self.notes.append('%s: deploys new %s inside the test: its constructor is not analysed' % (frame.label, ir.contract_name))
            self.assign(frame, st, ir.lvalue, ('u', 'new ' + str(ir.contract_name), frozenset()), ir)
            return None
        if isinstance(ir, (Send, Transfer)):
            return None
        if isinstance(ir, InternalDynamicCall):
            fv = self.val(frame, ir.function, st, ir)
            if isinstance(fv, tuple) and fv[:1] == ('fn',) and isinstance(fv[2], Function) and fv[2].nodes:
                args = self.arg_vals(frame, ir.arguments, st, ir)
                rv = self.bind_and_run(frame, fv[2], args, st, depth)
                self.set_ret(frame, st, ir, rv)
                return None
            self.unresolved.append('%s: internal dynamic call at %s' % (frame.label, self.where(ir)))
            if ir.lvalue is not None:
                self.assign(frame, st, ir.lvalue, ('u', 'dyncall', frozenset()), ir)
            return None
        lv = getattr(ir, 'lvalue', None)
        if lv is not None:
            rd = frozenset().union(*[deps(self.val(frame, r, st, ir)) for r in ir.read]) if ir.read else frozenset()
            self.assign(frame, st, lv, ('u', type(ir).__name__, rd), ir)
        return None

    def do_index(self, frame, ir, st):
        loc = self.location_of(frame, ir.variable_left, st, ir)
        key = self.val(frame, ir.variable_right, st, ir)
        name = ir.lvalue.name
        if loc and loc[0] == 'slotloc':
            _, owner, slot, typ = loc
            if isinstance(typ, MappingType):
                ks = key
                if isinstance(typ.type_from, ElementaryType) and typ.type_from.name in ('string', 'bytes'):
                    ks = ('u', 'bytes-key', deps(key))
                    self.unresolved.append('%s: mapping with bytes/string key at %s' % (frame.label, self.where(ir)))
                s = ('kec', (ks, slot))
                vt = typ.type_to
            elif isinstance(typ, ArrayType):
                vt = typ.type
                esize, efull = vt.storage_size
                if typ.is_dynamic:
                    base = ('kec', (slot,))
                else:
                    base = slot
                if efull or esize >= 32:
                    per = (esize + 31) // 32
                    s = mk_op('+', base, mk_op('*', key, K(per)) if per != 1 else key)
                    off, size = 0, 32
                else:
                    per_slot = 32 // esize
                    s = mk_op('+', base, mk_op('/', key, K(per_slot)))
                    if is_k(key):
                        off, size = (key[1] % per_slot) * esize, esize
                    else:
                        off, size = 0, 32
                        self.notes.append('%s: packed array element with symbolic index at %s (whole slot used)' % (frame.label, self.where(ir)))
                    frame.refs[name] = ('sto', owner, s, off, size, vt)
                    return None
            else:
                frame.refs[name] = ('val', ('u', 'index', deps(key)))
                return None
            if isinstance(vt, MappingType) or isinstance(vt, ArrayType) or (isinstance(vt, UserDefinedType) and isinstance(vt.type, Structure)):
                frame.refs[name] = ('slotloc', owner, s, vt)
            else:
                size = min(vt.storage_size[0], 32)
                frame.refs[name] = ('sto', owner, s, 0, size if size < 32 else 32, vt)
            return None
        if loc and loc[0] == 'mem':
            frame.refs[name] = ('mem', loc[1], loc[2] + (key,))
            return None
        if loc and loc[0] == 'val':
            t = loc[1]
            if isinstance(t, tuple) and t and t[0] == 'arr' and is_k(key) and key[1] < len(t[1]):
                frame.refs[name] = ('val', t[1][key[1]])
            else:
                frame.refs[name] = ('val', ('u', 'index', deps(t) | deps(key)))
            return None
        base = self.val(frame, ir.variable_left, st, ir)
        frame.refs[name] = ('val', ('u', 'index', deps(base) | deps(key)))
        return None

    def do_member(self, frame, ir, st):
        left, right = ir.variable_left, ir.variable_right
        fname = right.value if isinstance(right, Constant) else str(right)
        name = ir.lvalue.name
        if isinstance(left, Contract):
            sv = left.get_state_variable_from_name(fname)
            if sv is not None:
                if sv.is_constant:
                    frame.refs[name] = ('val', self.fold_constant(sv))
                else:
                    frame.refs[name] = ('val', ('u', 'member', frozenset()))
                return None
            fn = next((f for f in left.functions if f.name == fname), None)
            frame.refs[name] = ('val', ('fn', left.name, fn) if fn else ('u', 'member', frozenset()))
            return None
        if isinstance(left, Enum):
            frame.refs[name] = ('val', K(left.values.index(fname)) if fname in left.values else ('u', 'enum', frozenset()))
            return None
        # c.transferFrom (function ref for abi.encodeCall) or c.f.selector
        lt = getattr(left, 'type', None)
        if isinstance(lt, UserDefinedType) and isinstance(lt.type, Contract) and not isinstance(left, ReferenceVariable):
            fn = None
            for f in lt.type.functions:
                if f.name == fname:
                    fn = f
                    break
            if fn is not None:
                frame.refs[name] = ('val', ('fn', lt.type.name, fn, self.val(frame, left, st, ir)))
                return None
            for v in lt.type.state_variables:
                if v.name == fname:
                    frame.refs[name] = ('val', ('fn', lt.type.name, v, self.val(frame, left, st, ir)))
                    return None
        if isinstance(left, ReferenceVariable):
            ref = frame.refs.get(left.name)
            if ref and ref[0] == 'val' and isinstance(ref[1], tuple) and ref[1][:1] == ('fn',) and fname == 'selector':
                frame.refs[name] = ('val', ('sel', ref[1]))
                return None
        loc = self.location_of(frame, left, st, ir)
        if loc and loc[0] == 'slotloc':
            _, owner, slot, typ = loc
            if isinstance(typ, UserDefinedType) and isinstance(typ.type, Structure):
                sl = self.struct_layout(typ.type)
                if fname in sl:
                    so, off, size, mt = sl[fname]
                    s = mk_op('+', slot, K(so))
                    if isinstance(mt, (MappingType, ArrayType)) or (isinstance(mt, UserDefinedType) and isinstance(mt.type, Structure)):
                        frame.refs[name] = ('slotloc', owner, s, mt)
                    else:
                        frame.refs[name] = ('sto', owner, s, off, min(size, 32), mt)
                    return None
            if isinstance(typ, ArrayType) and fname == 'length':
                frame.refs[name] = ('len', owner, slot)
                return None
            frame.refs[name] = ('val', ('u', 'member ' + fname, frozenset()))
            self.unresolved.append('%s: storage member .%s at %s' % (frame.label, fname, self.where(ir)))
            return None
        if loc and loc[0] == 'mem':
            frame.refs[name] = ('mem', loc[1], loc[2] + (fname,))
            return None
        base = self.val(frame, left, st, ir)
        if isinstance(base, tuple) and base and base[0] == 'struct':
            frame.refs[name] = ('val', dict(base[1]).get(fname, ('u', fname, frozenset())))
        elif isinstance(base, tuple) and base and base[0] == 'p':
            frame.refs[name] = ('val', ('p', base[1] + '.' + fname))
        else:
            frame.refs[name] = ('val', ('u', 'member ' + fname, deps(base)))
        return None

    # ---------------- calls
    def bind_and_run(self, frame, fn, args, st, depth, owner=None, sender=None, value=None, contract=None, side=None, label=None):
        nf = Frame(fn, owner if owner is not None else frame.owner, sender if sender is not None else frame.sender,
                   value if value is not None else frame.value, side or frame.side, contract or frame.contract,
                   label or frame.label)
        if owner is None or owner == frame.owner:
            nf.entry, nf.entry_args = frame.entry, frame.entry_args
        for p, a in zip(fn.parameters, args):
            if isinstance(a, tuple) and a and a[0] == 'slotref':
                st.env[self.vid(nf, p)] = a
            else:
                st.env[self.vid(nf, p)] = a
        st2, rv = self.run_function(nf, st, depth + 1)
        # write the joined state back into st (in place)
        st.env.update({k: v for k, v in st2.env.items() if k[0] != id(nf)})
        st.storage = st2.storage
        st.writers = st2.writers
        st.block = st2.block
        st.balances = st2.balances
        st.prank = st2.prank
        st.sticky_prank = st2.sticky_prank
        # named returns
        if rv is None and fn.returns:
            vals = [st2.env.get(self.vid(nf, r), K(0)) for r in fn.returns]
            rv = vals[0] if len(vals) == 1 else vals
        return rv

    def arg_vals(self, frame, args, st, ir):
        out = []
        for a in args:
            if isinstance(a, ReferenceVariable):
                ref = frame.refs.get(a.name)
                if ref and ref[0] == 'slotloc':
                    out.append(('slotref', ref[1], ref[2], ref[3]))
                    continue
            if isinstance(a, StateVariable) and frame.side == 'target':
                loc = self.location_of(frame, a, st, ir)
                if loc and loc[0] == 'slotloc':
                    out.append(('slotref', loc[1], loc[2], loc[3]))
                    continue
            if isinstance(a, list):
                out.append(('arr', tuple(self.val(frame, x, st, ir) for x in a)))
                continue
            out.append(self.val(frame, a, st, ir))
        return out

    def do_internal_call(self, frame, ir, st, depth):
        fn = ir.function
        args = self.arg_vals(frame, ir.arguments, st, ir)
        if isinstance(fn, Modifier):
            self.bind_and_run(frame, fn, args, st, depth)
            return None
        rv = self.bind_and_run(frame, fn, args, st, depth)
        self.set_ret(frame, st, ir, rv)
        return None

    def do_library_call(self, frame, ir, st, depth):
        fn = ir.function
        args = self.arg_vals(frame, ir.arguments, st, ir)
        if isinstance(fn, Function) and fn.nodes:
            rv = self.bind_and_run(frame, fn, args, st, depth, contract=fn.contract)
            self.set_ret(frame, st, ir, rv)
        else:
            self.set_ret(frame, st, ir, ('u', 'lib ' + str(ir.function_name), frozenset().union(*[deps(a) for a in args]) if args else frozenset()))
        return None

    def set_ret(self, frame, st, ir, rv):
        if ir.lvalue is None:
            return
        if isinstance(rv, list):
            if isinstance(ir.lvalue, TupleVariable):
                st.env[self.vid(frame, ir.lvalue)] = ('tuple', tuple(rv))
                return
            rv = rv[0] if rv else ('u', 'ret', frozenset())
        if isinstance(ir.lvalue, TupleVariable):
            st.env[self.vid(frame, ir.lvalue)] = ('tuple', (rv,)) if not (isinstance(rv, tuple) and rv and rv[0] == 'tuple') else rv
            return
        if isinstance(rv, tuple) and rv and rv[0] == 'slotref' and isinstance(ir.lvalue, (TemporaryVariable, LocalVariable)):
            st.env[self.vid(frame, ir.lvalue)] = rv
            return
        self.assign(frame, st, ir.lvalue, rv if rv is not None else ('u', 'void', frozenset()), ir)

    def is_vm(self, frame, dest, st):
        t = getattr(dest, 'type', None)
        if isinstance(t, UserDefinedType) and isinstance(t.type, Contract) and t.type.name in ('Vm', 'VmSafe', 'Hevm'):
            return True
        return getattr(dest, 'name', '') in VM_ADDR_NAMES

    def do_solidity_call(self, frame, ir, st, depth):
        n = ir.function.name
        args = ir.arguments
        if n.startswith('require') or n.startswith('assert'):
            c = self.val(frame, args[0], st, ir)
            if frame.side == 'test' and n.startswith('require'):
                self.pin_check(c, 'require', ir)
            if is_k(c) and not c[1]:
                return ('dead',)
            return None
        if n.startswith('revert'):
            return ('dead',)
        if (n.startswith('keccak256') or n.startswith('sha3')) and n != 'keccak256(uint256,uint256)':  # Yul keccak256(off, len): memory model
            a = self.val(frame, args[0], st, ir)
            if isinstance(a, tuple) and a and a[0] == 'packed':
                self.assign(frame, st, ir.lvalue, kec_of(a[1], a[2]) if all(w is not None for w in a[1]) else ('u', 'kec', deps(a)), ir)
            elif isinstance(a, tuple) and a and a[0] == 'enc':
                self.assign(frame, st, ir.lvalue, ('kec', a[1]), ir)
            else:
                self.assign(frame, st, ir.lvalue, ('kec', (a,)), ir)
            return None
        if n.startswith('abi.encodeCall'):
            fref = self.val(frame, args[0], st, ir)
            inner = args[1] if len(args) > 1 else []
            vals = [self.val(frame, x, st, ir) for x in inner] if isinstance(inner, list) else [self.val(frame, inner, st, ir)]
            self.assign(frame, st, ir.lvalue, ('calldata', fref, tuple(vals)), ir)
            return None
        if n.startswith('abi.encodeWithSelector'):
            sel = self.val(frame, args[0], st, ir)
            vals = tuple(self.val(frame, x, st, ir) for x in args[1:])
            fref = sel[1] if isinstance(sel, tuple) and sel and sel[0] == 'sel' else None
            self.assign(frame, st, ir.lvalue, ('calldata', fref, vals) if fref else ('u', 'calldata', frozenset().union(*[deps(v) for v in vals]) if vals else frozenset()), ir)
            return None
        if n.startswith('abi.encodeWithSignature'):
            sig = args[0].value if isinstance(args[0], Constant) else None
            vals = tuple(self.val(frame, x, st, ir) for x in args[1:])
            self.assign(frame, st, ir.lvalue, ('calldata', ('sig', sig), vals), ir)
            return None
        if n.startswith('abi.encodePacked'):
            parts = []
            for x in args:
                vx = self.val(frame, x, st, ir)
                w = packed_width(getattr(x, 'type', None), vx)
                if w is None:
                    parts = None
                    break
                if isinstance(vx, tuple) and vx[:1] == ('str',):
                    bs = vx[1].encode()
                    vx = K(int.from_bytes(bs, 'big')) if bs else K(0)
                if w:
                    parts.append((vx, w))
            if parts is None:
                self.assign(frame, st, ir.lvalue, ('u', 'encodePacked', frozenset().union(*[deps(self.val(frame, x, st, ir)) for x in args])), ir)
            else:
                words, ln = packed_words(parts)
                self.assign(frame, st, ir.lvalue, ('packed', tuple(words), ln), ir)
            return None
        if n.startswith('abi.encode'):
            vals = tuple(self.val(frame, x, st, ir) for x in args)
            self.assign(frame, st, ir.lvalue, ('enc', vals), ir)
            return None
        if n.startswith('abi.decode'):
            a = self.val(frame, args[0], st, ir)
            self.assign(frame, st, ir.lvalue, ('u', 'abi.decode', deps(a)), ir)
            return None
        if n.startswith('type('):
            self.assign(frame, st, ir.lvalue, ('u', n, frozenset()), ir)
            return None
        if n.startswith('balance(address)') or n == 'balance(address)':
            a = self.val(frame, args[0], st, ir)
            v = st.balances.get(a, ('env', 'balance(%s)' % pretty(a, self.nm)))
            if frame.side == 'target':
                self.env_reads.append((frame.label, 'balance(%s)' % pretty(a, self.nm), v, self.where(ir)))
            self.assign(frame, st, ir.lvalue, v, ir)
            return None
        if n.startswith('gasleft'):
            self.assign(frame, st, ir.lvalue, ('u', 'gasleft', frozenset()), ir)
            return None
        r = self.yul(frame, ir, st, n.split("(")[0], args, depth)
        if r is not NotImplemented:
            return r
        vals = [self.val(frame, x, st, ir) for x in args]
        if ir.lvalue is not None:
            self.assign(frame, st, ir.lvalue, ('u', n.split('(')[0], frozenset().union(*[deps(v) for v in vals]) if vals else frozenset()), ir)
        return None

    YUL_BIN = {'add': '+', 'sub': '-', 'mul': '*', 'div': '/', 'mod': '%', 'and': '&', 'or': '|', 'xor': '^',
               'eq': '==', 'lt': '<', 'gt': '>', 'exp': '**'}
    YUL_ENV = {'chainid': 'block.chainid', 'timestamp': 'block.timestamp', 'number': 'block.number',
               'origin': 'tx.origin', 'basefee': 'block.basefee', 'coinbase': 'block.coinbase',
               'prevrandao': 'block.prevrandao', 'difficulty': 'block.prevrandao', 'gasprice': 'tx.gasprice',
               'gaslimit': 'block.gaslimit', 'blobbasefee': 'block.blobbasefee'}

    def yul(self, frame, ir, st, name, args, depth=0):
        """Yul builtins as Slither lifts them (SOLIDITY_CALL sload(uint256) ...)."""
        v = lambda i: self.val(frame, args[i], st, ir)
        mkey = (id(frame), '#mem')
        mt = st.env.get(mkey, ('memseg', ()))
        segs = list(mt[1]) if isinstance(mt, tuple) and mt[:1] == ('memseg',) else []  # joined paths differ: unknown

        def save():
            st.env[mkey] = ('memseg', tuple(segs[-64:]))

        def put(o, val, w):
            # drop segments the new one hides completely
            segs[:] = [sg for sg in segs if not (o <= sg[0] and sg[0] + sg[2] <= o + w)]
            segs.append((o, val, w))
            save()
        if name in self.YUL_BIN and len(args) == 2:
            self.assign(frame, st, ir.lvalue, mk_op(self.YUL_BIN[name], v(0), v(1)), ir)
            return None
        if name in ('shl', 'shr') and len(args) == 2:  # shl(shift, value)
            self.assign(frame, st, ir.lvalue, mk_op('<<' if name == 'shl' else '>>', v(1), v(0)), ir)
            return None
        if name == 'iszero':
            self.assign(frame, st, ir.lvalue, mk_op('==', v(0), K(0)), ir)
            return None
        if name == 'not':
            self.assign(frame, st, ir.lvalue, mk_un('~', v(0)), ir)
            return None
        if name in self.YUL_ENV:
            nn = self.YUL_ENV[name]
            t = st.block.get(nn, ('env', nn))
            if frame.side == 'target':
                self.env_reads.append((frame.label, nn, t, self.where(ir)))
            self.assign(frame, st, ir.lvalue, t, ir)
            return None
        if name == 'caller':
            self.assign(frame, st, ir.lvalue, frame.sender, ir)
            return None
        if name == 'callvalue':
            self.assign(frame, st, ir.lvalue, frame.value, ir)
            return None
        if name == 'address':
            self.assign(frame, st, ir.lvalue, frame.owner, ir)
            return None
        if name in ('sload', 'tload'):
            slot = v(0)
            if frame.side == 'test':
                self.assign(frame, st, ir.lvalue, ('u', 'test sload', frozenset()), ir)
                return None
            val = self.sload(frame, st, ('sto', frame.owner, slot, 0, 32, None), ir, what='assembly %s' % name)
            self.assign(frame, st, ir.lvalue, val, ir)
            return None
        if name in ('sstore', 'tstore'):
            if frame.side == 'target':
                self.sstore(frame, st, ('sto', frame.owner, v(0), 0, 32, None), v(1), frame.label + ' (assembly)')
            return None
        if name in ('mstore', 'mstore8'):
            off = v(0)
            if is_k(off) and off[1] < (1 << 32):
                if name == 'mstore':
                    put(off[1], v(1), 32)
                else:
                    put(off[1], mk_op('&', v(1), K(0xff)), 1)
            else:
                segs.clear()  # write at an unknown address: forget memory
                save()
            return None
        if name == 'mload':
            off = v(0)
            t = seg_word(segs, off[1]) if is_k(off) and off[1] < (1 << 32) else None
            self.assign(frame, st, ir.lvalue, t if t is not None else ('u', 'mload', frozenset()), ir)
            return None
        if name == 'keccak256' and len(args) == 2:
            off, ln = v(0), v(1)
            words = None
            if is_k(off) and is_k(ln) and off[1] < (1 << 32) and 0 < ln[1] <= 32 * 16:
                pad = (-ln[1]) % 32
                segs2 = segs + ([(off[1] + ln[1], K(0), pad)] if pad else [])  # bytes past the end are not hashed
                words = [seg_word(segs2, a) for a in range(off[1], off[1] + ln[1], 32)]
                if any(w is None for w in words):
                    words = None
            if words is not None:
                self.assign(frame, st, ir.lvalue, kec_of(words, ln[1]), ir)
            else:
                self.unresolved.append('%s: assembly keccak256 over memory the tool does not know (unwritten bytes or unknown offset) at %s'
                                       % (frame.label, self.where(ir)))
                self.assign(frame, st, ir.lvalue, ('u', 'asm keccak', frozenset().union(*[deps(sg[1]) for sg in segs])), ir)
            return None
        if name in ('return', 'revert', 'stop', 'invalid', 'selfdestruct'):
            return ('dead',) if name in ('revert', 'invalid') else None
        if name == 'delegatecall' and len(args) >= 4:
            # forwarding the call's own calldata to a linked library / known contract
            # (`calldatacopy(0, 0, calldatasize()); delegatecall(gas(), lib, 0, calldatasize(), 0, 0)`):
            # run the function with the entry function's name and arguments in this storage
            tgt = v(1)
            if isinstance(tgt, tuple) and tgt[:1] == ('contract',) and frame.entry is not None and frame.side == 'target':
                lib = self.contract_by_name(tgt[1])
                cands = [f for f in (lib.functions if lib else []) if f.name == frame.entry.name and f.is_implemented
                         and len(f.parameters) == len(frame.entry.parameters) and f.visibility in ('external', 'public')]
                if len(cands) == 1:
                    self.bind_and_run(frame, cands[0], frame.entry_args or [], st, depth,
                                      owner=frame.owner, contract=lib, side='target')
                    self.assign(frame, st, ir.lvalue, ('u', 'delegatecall ok', frozenset()), ir)
                    return None
        if name in ('call', 'staticcall', 'delegatecall', 'callcode'):
            self.unresolved.append('%s: assembly %s at %s: callee not analysed' % (frame.label, name, self.where(ir)))
            self.assign(frame, st, ir.lvalue, ('u', name, frozenset()), ir)
            return None
        if name in ('balance', 'selfbalance'):
            who = v(0) if name == 'balance' else frame.owner
            t = st.balances.get(who, ('env', 'balance(%s)' % pretty(who, self.nm)))
            if frame.side == 'target':
                self.env_reads.append((frame.label, 'balance(%s)' % pretty(who, self.nm), t, self.where(ir)))
            self.assign(frame, st, ir.lvalue, t, ir)
            return None
        return NotImplemented

    def pin_check(self, c, how, ir):
        # x == const  pins a symbolic argument to one value
        if isinstance(c, tuple) and c and c[0] == 'op' and c[1] == '==':
            a, b = c[2], c[3]
            if (is_k(a) and deps(b)) or (is_k(b) and deps(a)):
                self.pins.append((how, pretty(c, self.nm), self.where(ir)))

    def do_vm(self, frame, ir, st, depth):
        fname = ir.function_name
        args = [self.val(frame, a, st, ir) for a in ir.arguments]
        if fname == 'store':
            owner, slot, value = args[0], args[1], args[2]
            label = 'vm.store@%s' % self.where(ir)
            self.sstore(frame, st, ('sto', owner, slot, 0, 32, None), value, label)
            alts, _c = expand_phi(slot)
            for sl_ in alts:
                self.stores.append((owner, sl_, value, self.where(ir)))
            return None
        if fname == 'load':
            owner, slot = args[0], args[1]
            alts, cond = expand_phi(slot)
            self.set_ret(frame, st, ir, mk_phi([self.lookup_word(st, owner, a) for a in alts], cond))
            return None
        if fname == 'prank':
            st.prank = args[0]
            return None
        if fname == 'startPrank':
            st.sticky_prank = args[0]
            return None
        if fname == 'stopPrank':
            st.sticky_prank = None
            return None
        if fname == 'warp':
            st.block['block.timestamp'] = args[0]
            return None
        if fname == 'roll':
            st.block['block.number'] = args[0]
            return None
        if fname == 'chainId':
            st.block['block.chainid'] = args[0]
            return None
        if fname == 'fee':
            st.block['block.basefee'] = args[0]
            return None
        if fname == 'txGasPrice':
            st.block['tx.gasprice'] = args[0]
            return None
        if fname == 'coinbase':
            st.block['block.coinbase'] = args[0]
            return None
        if fname in ('prevrandao', 'difficulty'):
            st.block['block.prevrandao'] = args[0]
            return None
        if fname == 'deal' and len(args) == 2:
            st.balances[args[0]] = args[1]
            return None
        if fname == 'assume':
            self.pin_check(args[0], 'vm.assume', ir)
            if is_k(args[0]) and not args[0][1]:
                return ('dead',)
            return None
        if fname in ('etch', 'mockCall', 'mockCallRevert', 'mockFunction', 'setArbitraryStorage', 'copyStorage', 'deal'):
            self.notes.append('test uses vm.%s at %s: not modelled, check by hand' % (fname, self.where(ir)))
            return None
        if ir.lvalue is not None:
            self.set_ret(frame, st, ir, ('u', 'vm.' + fname, frozenset().union(*[deps(a) for a in args]) if args else frozenset()))
        return None

    def take_sender(self, frame, st):
        if frame.side != 'test':
            return frame.owner
        if st.prank is not None:
            s = st.prank
            st.prank = None
            return s
        if st.sticky_prank is not None:
            return st.sticky_prank
        return frame.owner

    def resolve_owner_contract(self, frame, dest, st, ir):
        """(owner term, Contract) for a call destination."""
        t = getattr(dest, 'type', None)
        c = None
        if isinstance(t, UserDefinedType) and isinstance(t.type, Contract):
            c = t.type
        owner = self.val(frame, dest, st, ir)
        if isinstance(owner, tuple) and owner[:1] == ('tv',) and self.bindings:
            # the probe saw which contract's code runs at this variable's address: trust it over
            # the declared type (a clone cast to another contract type runs its own implementation)
            b = self.bindings.get(owner[1])
            impl = b.get('impl') if b else None
            if impl:
                bc = self.contract_by_name(impl)
                if bc is not None:
                    if c is not None and bc.name != c.name:
                        self.notes.append('%s: %s is declared %s but runs %s (probe)' % (frame.label, owner[1], c.name, bc.name))
                    c = bc
        if isinstance(owner, tuple) and owner and owner[0] == 'tv' and c is None:
            # address-typed test variable: find its declared type
            sv = self.test_contract.get_state_variable_from_name(owner[1])
            if sv is not None and isinstance(sv.type, UserDefinedType) and isinstance(sv.type.type, Contract):
                c = sv.type.type
        return owner, c

    def do_high_call(self, frame, ir, st, depth):
        if frame.side == 'test' and self.is_vm(frame, ir.destination, st):
            return self.do_vm(frame, ir, st, depth)
        dest = ir.destination
        dname = getattr(dest, 'name', '')
        if dname in ('console', 'console2', 'safeconsole'):
            return None
        owner, c = self.resolve_owner_contract(frame, dest, st, ir)
        if frame.side == 'test' and isinstance(owner, tuple) and owner == ('this',):
            # this.f(...) on the test itself: run inline as test code
            fn = ir.function
            if isinstance(fn, Function):
                args = self.arg_vals(frame, ir.arguments, st, ir)
                rv = self.bind_and_run(frame, fn, args, st, depth)
                self.set_ret(frame, st, ir, rv)
            return None
        fn = ir.function
        args = self.arg_vals(frame, ir.arguments, st, ir)
        value = self.val(frame, ir.call_value, st, ir) if ir.call_value is not None else K(0)
        sender = self.take_sender(frame, st)
        rv = self.call_contract(frame, owner, c, fn, args, sender, value, st, depth, ir)
        self.set_ret(frame, st, ir, rv)
        return None

    def do_low_call(self, frame, ir, st, depth):
        owner, c = self.resolve_owner_contract(frame, ir.destination, st, ir)
        data = self.val(frame, ir.arguments[0], st, ir) if ir.arguments else None
        value = self.val(frame, ir.call_value, st, ir) if ir.call_value is not None else K(0)
        sender = self.take_sender(frame, st)
        if isinstance(data, tuple) and data and data[0] == 'phi' and all(isinstance(x, tuple) and x[:1] == ('calldata',) for x in data[1]):
            # calldata picked by a branch: run every alternative, join like a branch
            outs, rvs = [], []
            for alt in sorted(data[1], key=repr):
                s2 = st.copy()
                rv = self.low_call_one(frame, ir, owner, c, alt, value, sender, s2, depth)
                outs.append(s2)
                rvs.append(rv)
            j = join_states(outs, data[2])
            st.env, st.storage, st.writers, st.block, st.balances = j.env, j.storage, j.writers, j.block, j.balances
            self.set_ret(frame, st, ir, ('tuple', (('u', 'ok', frozenset(data[2])), mk_phi([r if not isinstance(r, list) else ('tuple', tuple(r)) for r in rvs], data[2]))))
            return None
        rv = self.low_call_one(frame, ir, owner, c, data, value, sender, st, depth)
        if rv is not False:
            self.set_ret(frame, st, ir, ('tuple', (('u', 'ok', deps(rv) if isinstance(rv, tuple) else frozenset()), rv if not isinstance(rv, list) else ('tuple', tuple(rv)))))
        return None

    def low_call_one(self, frame, ir, owner, c, data, value, sender, st, depth):
        fn, args = None, []
        if isinstance(data, tuple) and data and data[0] == 'calldata':
            fref, args = data[1], list(data[2])
            if isinstance(fref, tuple) and fref and fref[0] == 'fn':
                fn = fref[2]
                if c is None and len(fref) > 3:
                    pass
            elif isinstance(fref, tuple) and fref and fref[0] == 'sig' and c is not None and fref[1]:
                sig = fref[1].replace(' ', '')
                for f in c.functions:
                    if f.full_name == sig:
                        fn = f
                        break
        if fn is None:
            self.unresolved.append('%s: low-level %s with calldata the tool cannot decode at %s' % (frame.label, ir.function_name, self.where(ir)))
            self.set_ret(frame, st, ir, ('tuple', (('u', 'ok', frozenset()), ('u', 'ret', frozenset()))))
            return False
        if ir.function_name == 'delegatecall':
            self.unresolved.append('%s: delegatecall at %s' % (frame.label, self.where(ir)))
        return self.call_contract(frame, owner, c, fn, args, sender, value, st, depth, ir)

    def call_contract(self, frame, owner, c, fn, args, sender, value, st, depth, ir):
        """Run fn (Function or public StateVariable getter) on contract c at `owner`."""
        if c is None:
            self.unresolved.append('%s: call to %s on an address of unknown type at %s' % (frame.label, getattr(fn, 'name', fn), self.where(ir)))
            return ('u', 'extcall', frozenset())
        # most-derived implementation in c
        impl = None
        if isinstance(fn, Function):
            for f in c.functions:
                if f.full_name == fn.full_name and f.is_implemented:
                    impl = f
                    break
        top = frame.side == 'test'
        self.nm.owner_types.setdefault(owner, c.name)
        self.layout(c)
        if impl is None and isinstance(fn, StateVariable):
            label = '%s.%s(getter)' % (pretty(owner, self.nm), fn.name) if top else frame.label
            if top:
                self.calls.append(dict(label=label, fn=fn.name + '()', view=True, sender=pretty(sender, self.nm), args=[pretty(a, self.nm) for a in args], where=self.where(ir)))
            return self.getter(frame, owner, c, fn, args, st, label, ir)
        if impl is None:
            if c.is_interface or not any(f.full_name == getattr(fn, 'full_name', '') for f in c.functions):
                self.unresolved.append('%s: call %s.%s: interface or no implementation; callee storage not analysed (%s)'
                                       % (frame.label, c.name, getattr(fn, 'name', '?'), self.where(ir)))
                return ('u', 'extcall', frozenset().union(*[deps(a) for a in args]) if args else frozenset())
            for f in c.functions:
                if f.full_name == fn.full_name:
                    impl = f
            if impl is None:
                return ('u', 'extcall', frozenset())
        view = impl.view or impl.pure
        label = '%s.%s(%s)' % (pretty(owner, self.nm), impl.name, ', '.join(pretty(a, self.nm) for a in args)) if top else frame.label
        if top:
            self.calls.append(dict(label=label, fn=impl.canonical_name, view=view, sender=pretty(sender, self.nm),
                                   args=[pretty(a, self.nm) for a in args], where=self.where(ir)))
        nf = Frame(impl, owner, sender, value, 'target', c, label)
        nf.entry, nf.entry_args = impl, list(args)
        for p, a in zip(impl.parameters, args):
            st.env[self.vid(nf, p)] = a
        st2, rv = self.run_function(nf, st, depth + 1)
        st.storage, st.writers, st.block, st.balances = st2.storage, st2.writers, st2.block, st2.balances
        if rv is None and impl.returns:
            vals = [st2.env.get(self.vid(nf, r), K(0)) for r in impl.returns]
            rv = vals[0] if len(vals) == 1 else vals
        return rv

    def getter(self, frame, owner, c, var, args, st, label, ir):
        lay = self.layout(c)
        if var.is_constant:
            return self.fold_constant(var)
        if getattr(var, 'is_immutable', False):
            self.reads.append(Read(ctx=label, owner=owner, slot=None, off=None, size=None, value=('imm', c.name, var.name),
                                   where=self.where(ir), what=var.name, writers=frozenset()))
            return ('imm', c.name, var.name)
        if var.name not in lay:
            return ('u', 'getter', frozenset())
        slot, off, size, typ = lay[var.name]
        s = K(slot)
        t = typ
        nf = Frame(None, owner, None, K(0), 'target', c, label)
        for a in args:
            if isinstance(t, MappingType):
                s = ('kec', (a, s))
                t = t.type_to
            elif isinstance(t, ArrayType):
                s = mk_op('+', ('kec', (s,)) if t.is_dynamic else s, a)
                t = t.type
        if isinstance(t, UserDefinedType) and isinstance(t.type, Structure):
            return ('u', 'struct getter', frozenset())
        sz = min(t.storage_size[0], 32) if not args else min(t.storage_size[0], 32)
        o = off if not args else 0
        return self.sload(nf, st, ('sto', owner, s, o, sz if sz < 32 else 32, t), ir, what=var.name)


# ---------------------------------------------------------------- classification + report
ORDER = ['CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE', 'FIXED', 'SYMBOLIC']
BAD = ('CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE')


def classify(r):
    v = r.value
    if r.slot is None:
        return 'IMMUTABLE'
    if isinstance(v, tuple) and v[:1] == ('alias',):
        return 'MAY-ALIAS'
    init = ('stf', r.owner, r.slot, r.off, r.size)
    st_leaves = leaves(v, 'stf')
    own_init = {l for l in st_leaves if l[1] == r.owner and l[2] == r.slot}
    if v == init or (isinstance(v, tuple) and v and v[0] == 'stf' and v[1] == r.owner and v[2] == r.slot):
        return 'CONCRETE'
    if own_init:
        return 'PARTIAL'
    if deps(v):
        return 'SYMBOLIC'
    if any(l for l in leaves(v, 'u')):
        return 'UNRESOLVED'
    return 'FIXED'


def parse_args(argv=None):
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('target', help='a .sol file that imports every spec (compiled with solc, not forge)')
    ap.add_argument('--solc', required=True)
    ap.add_argument('--remap', action='append', default=[])
    ap.add_argument('--allow-paths', default='')
    ap.add_argument('--remappings', default='', help='a remappings.txt (context remappings allowed)')
    ap.add_argument('--solc-args', default='', help='extra solc arguments, e.g. "--base-path ."')
    ap.add_argument('--prefix', default='prove_,check_')
    ap.add_argument('--match', default='')
    ap.add_argument('--json', default='')
    ap.add_argument('--show', default=','.join(['CONCRETE', 'MAY-ALIAS', 'PARTIAL', 'UNRESOLVED', 'IMMUTABLE', 'FIXED', 'SYMBOLIC']))
    ap.add_argument('--max-ops', type=int, default=400000)
    ap.add_argument('--time-limit', type=float, default=120.0, help='seconds of analysis per test (then INCOMPLETE)')
    ap.add_argument('--mem-limit', type=int, default=3072, help='MB of extra memory per test (then INCOMPLETE)')
    ap.add_argument('--bindings', default='', help='runtime bindings of test variables (symdyn.py probe)')
    ap.add_argument('--trace', action='store_true', help='print every IR op to stderr (debug)')
    ap.add_argument('--shard', default='', help='k/n: analyse every n-th test starting at k')
    return ap.parse_args(argv)


def load_slither(a):
    remaps = list(a.remap)
    if a.remappings:
        remaps += [l.strip() for l in open(a.remappings) if l.strip() and not l.lstrip().startswith('#')]
    solc_args = ' '.join(x for x in [('--allow-paths %s' % a.allow_paths) if a.allow_paths else '', a.solc_args] if x)
    return Slither(a.target, solc=a.solc, solc_remaps=remaps, solc_args=solc_args, compile_force_framework='solc')


def in_big_stack(fn, *args):
    """Run fn in a thread with a large stack: deep call chains in big protocols exceed the
    default recursion limit."""
    import threading
    sys.setrecursionlimit(30000)
    threading.stack_size(1 << 30)
    out = {}

    def go():
        try:
            out['r'] = fn(*args)
        except BaseException as e:  # re-raised in the caller
            out['e'] = e
    t = threading.Thread(target=go)
    t.start()
    t.join()
    if 'e' in out:
        raise out['e']
    return out.get('r')


def main():
    a = parse_args()
    in_big_stack(lambda: run(load_slither(a), a))


def run(sl, a):
    global TRACE, BINDINGS
    TRACE = a.trace
    BINDINGS = json.load(open(a.bindings)) if a.bindings else {}
    prefixes = tuple(p for p in a.prefix.split(',') if p)
    show = set(a.show.split(','))
    report = []
    abs_slots = {}
    seen = set()
    for c in sorted(sl.contracts, key=lambda c: c.name):
        if c.is_interface or c.is_abstract:
            continue
        for f in c.functions:
            if not f.name.startswith(prefixes) or not f.is_implemented:
                continue
            if a.match and a.match not in f.name:
                continue
            if f.visibility not in ('public', 'external'):
                continue
            key = (c.name, f.name)
            if key in seen:
                continue
            seen.add(key)
            idx = len(seen) - 1
            if a.shard:
                k, n = map(int, a.shard.split('/'))
                if idx % n != k:
                    continue
            t0 = time.time()
            an = Analyzer(sl, max_ops=a.max_ops, time_limit=a.time_limit, mem_limit_mb=a.mem_limit)
            try:
                complete = an.analyze_test(c, f)
                report.append(summarise(an, c, f, complete))
                for k_, v_ in an.nm.abs_slots.items():
                    abs_slots.setdefault(str(k_), [[o, sz, n] for (o, sz, n, _t) in v_])
            except Exception as e:  # one broken test must not lose the others
                import traceback
                traceback.print_exc()
                print('PROGRESS CRASH %s.%s %s' % (c.name, f.name, e), file=sys.__stderr__, flush=True)
                report.append(dict(test='%s.%s' % (c.name, f.name), crashed=str(e)))
                continue
            print('PROGRESS %d %s.%s %.1fs complete=%s' % (idx, c.name, f.name, time.time() - t0, complete), file=sys.__stderr__, flush=True)
    out_text(report, show)
    if a.json:
        # layouts, selectors and constant names, for symdyn.py
        layouts, sigs, consts = {}, {}, {}
        for c in sl.contracts:
            if c.is_interface:
                continue
            an = Analyzer(sl)
            lay = an.layout(c)
            layouts[c.name] = {str(sl_): [[o, sz, n] for (o, sz, n, _t) in v] for (cn, sl_), v in an.nm.slotnames.items() if cn == c.name}
            sigs[c.name] = sorted(set([f.solidity_signature for f in c.functions if f.visibility in ('public', 'external')] +
                                      [v.solidity_signature for v in c.state_variables if v.visibility == 'public' and hasattr(v, 'solidity_signature')]))
            for v in c.state_variables:
                if v.is_constant:
                    t = an.fold_constant(v)
                    if is_k(t) and t[1] > 255:
                        consts.setdefault(str(t[1]), v.name)
        with open(a.json, 'w') as fh:
            json.dump(dict(tests=[t for t in report if 'crashed' not in t], crashed=[t for t in report if 'crashed' in t],
                           layouts=layouts, abs_slots=abs_slots, signatures=sigs, const_names=consts,
                           contract_kinds={c.name: ('interface' if c.is_interface else 'library' if c.is_library
                                                    else 'abstract' if c.is_abstract else 'contract') for c in sl.contracts}), fh, indent=1)


SER_MAX_NODES = 3000


def rss_bytes():
    try:
        with open('/proc/self/statm') as fh:
            return int(fh.read().split()[1]) * os.sysconf('SC_PAGE_SIZE')
    except (OSError, ValueError):
        return 0


def short(text, n=400):
    return text if len(text) <= n else text[:n] + '…(%d chars)' % len(text)


def ser(t):
    """JSON form of a term, for symdyn.py to evaluate with concrete arguments. Terms past
    SER_MAX_NODES nodes are exported as unknown (the dynamic side then cannot match them)."""
    budget = [SER_MAX_NODES]
    out = _ser(t, budget)
    return out if budget[0] >= 0 else ['u', 'term too large to export']


def _ser(t, budget):
    budget[0] -= 1
    if budget[0] < 0:
        return None
    if isinstance(t, frozenset):
        return sorted((_ser(x, budget) for x in t), key=repr)
    if isinstance(t, tuple):
        return [_ser(x, budget) for x in t]
    if isinstance(t, (int, str)) or t is None:
        return t
    return str(t)


def summarise(an, c, f, complete):
    nm = an.nm
    agg = OrderedDict()
    for r in an.reads:
        if r.slot is None:
            k = (r.ctx, 'imm', r.what)
            name = '%s (immutable)' % r.what
        else:
            k = (r.ctx, pretty(r.owner, nm), r.slot, r.off, r.size)
            name = slot_name(r.owner, r.slot, r.off, r.size, nm)
        cls = classify(r)
        e = agg.setdefault(k, dict(ctx=r.ctx, owner=pretty(r.owner, nm), slot=name, classes=set(), values=set(), where=set(), writers=set(), deps=set(),
                                   slot_term=ser(r.slot), owner_term=ser(r.owner)))
        e['classes'].add(cls)
        e['values'].add(short(pretty(r.value, nm)))
        e['where'].add(r.where)
        e['writers'] |= set(r.writers)
        e['deps'] |= set(deps(r.value))
    rows = []
    order = ORDER
    view_of = {}
    for cl in an.calls:
        view_of[cl['label']] = view_of.get(cl['label'], True) and cl['view']
    has_mut = any(not v for v in view_of.values())
    for e in agg.values():
        cls = min(e['classes'], key=order.index)
        observer = has_mut and view_of.get(e['ctx'], False)
        rows.append(dict(ctx=e['ctx'], observer=observer, owner=e['owner'], slot=e['slot'], slot_term=e['slot_term'], owner_term=e['owner_term'],
                         cls=cls, all_classes=sorted(e['classes']),
                         value=sorted(e['values'])[:4], deps=sorted(e['deps']), read_at=sorted(e['where']),
                         written_by=sorted(e['writers'])))
    envs = OrderedDict()
    for (ctx, name, t, where) in an.env_reads:
        e = envs.setdefault((ctx, name), dict(ctx=ctx, name=name, values=set(), deps=set(), where=set()))
        e['values'].add(pretty(t, nm))
        e['deps'] |= set(deps(t))
        e['where'].add(where)
    env_rows = [dict(ctx=e['ctx'], name=e['name'], cls='SYMBOLIC' if e['deps'] else 'CONCRETE', value=sorted(e['values']),
                     deps=sorted(e['deps']), read_at=sorted(e['where'])) for e in envs.values()]
    params = [p.name for p in f.parameters]
    used = set()
    for r in rows:
        used |= {d.split('.')[0] for d in r['deps']}
    for e in env_rows:
        used |= {d.split('.')[0] for d in e['deps']}
    def flat(t, path):
        if isinstance(t, UserDefinedType) and isinstance(t.type, Structure):
            out = []
            for m in t.type.elems_ordered:
                out += flat(m.type, path + '.' + m.name)
            return out
        if isinstance(t, ElementaryType) and t.name not in ('string', 'bytes'):
            return [path]
        if isinstance(t, UserDefinedType) and isinstance(t.type, (Contract, Enum)):
            return [path]
        return [None]  # dynamic: cannot name its words
    words = []
    for p_ in f.parameters:
        words += flat(p_.type, p_.name)

    def flat_t(t):
        if isinstance(t, UserDefinedType) and isinstance(t.type, Structure):
            out = []
            for m in t.type.elems_ordered:
                out += flat_t(m.type)
            return out
        return [str(t)]
    wtypes = []
    for p_ in f.parameters:
        wtypes += flat_t(p_.type)
    owners = {}
    for o, cname in nm.owner_types.items():
        if isinstance(o, tuple) and o[:1] == ('tv',):
            owners[o[1]] = cname
    writes = []
    seen_w = set()
    for (ctx, o, sl_, off, size, kind) in an.writes:
        if (ctx, o, sl_, off, size, kind) in seen_w:
            continue
        seen_w.add((ctx, o, sl_, off, size, kind))
        names = {slot_name(o, sl_, off, size, nm), word_name(o, sl_, nm)}
        cname = nm.owner_types.get(o)
        if is_k(sl_) and cname:
            names |= {n for (_o, _s, n, _t) in nm.slotnames.get((cname, sl_[1]), [])}
        writes.append(dict(ctx=ctx, names=sorted(names), kind=kind, slot_term=ser(sl_), owner_term=ser(o)))
    meta = dict(contract=c.name, function=f.name, file=os.path.abspath(f.source_mapping.filename.absolute),
                params=[dict(name=p_.name, type=str(p_.type),
                             ref=isinstance(p_.type, ArrayType) or (isinstance(p_.type, ElementaryType) and p_.type.name in ('string', 'bytes'))
                             or (isinstance(p_.type, UserDefinedType) and isinstance(p_.type.type, Structure)))
                        for p_ in f.parameters],
                arg_words=words, arg_types=wtypes, owners=owners, view=f.view,
                addr_vars=sorted(v.name for v in c.state_variables
                                 if not v.is_constant and not getattr(v, 'is_immutable', False)
                                 and ((isinstance(v.type, ElementaryType) and v.type.name in ('address', 'address payable'))
                                      or (isinstance(v.type, UserDefinedType) and isinstance(v.type.type, Contract)))))
    return dict(test='%s.%s' % (c.name, f.name), meta=meta, complete=complete, calls=an.calls, reads=rows, env=env_rows, writes=writes,
                stores=[dict(owner=pretty(o, nm), slot=short(word_name(o, s, nm)), value=short(pretty(v, nm)), deps=sorted(deps(v)), at=w)
                        for (o, s, v, w) in an.stores],
                pins=an.pins, notes=sorted(set(an.notes)), unresolved=sorted(set(an.unresolved)), params=params)


def word_name(owner, slot, nm):
    cname = nm.owner_types.get(owner)
    if is_k(slot) and cname and len(nm.slotnames.get((cname, slot[1]), [])) > 1:
        return 'slot %d {%s}' % (slot[1], ', '.join('%s@%d' % (n, o) for (o, _s, n, _t) in sorted(nm.slotnames[(cname, slot[1])])))
    return slot_name(owner, slot, 0, 32, nm)


def out_text(report, show):
    for t in report:
        if 'crashed' in t:
            print('=' * 110)
            print('%s  [CRASHED: analysis failed, check by hand]  %s' % (t['test'], t['crashed']))
            continue
        main_rows = [r for r in t['reads'] if not r['observer']]
        obs_rows = [r for r in t['reads'] if r['observer']]
        cnt = lambda rows, c: sum(1 for r in rows if r['cls'] == c)
        n_bad = sum(1 for r in main_rows if r['cls'] in BAD) + len(t['unresolved']) + sum(1 for e in t['env'] if e['cls'] == 'CONCRETE')
        flag = 'INCOMPLETE' if not t['complete'] else ('OK' if not n_bad else 'CHECK')
        print('=' * 110)
        print('%s  [%s]  concrete=%d may-alias=%d partial=%d unresolved=%d immutable=%d env-concrete=%d | observer-concrete=%d%s' % (
            t['test'], flag, cnt(main_rows, 'CONCRETE'), cnt(main_rows, 'MAY-ALIAS'), cnt(main_rows, 'PARTIAL'),
            cnt(main_rows, 'UNRESOLVED') + len(t['unresolved']), cnt(main_rows, 'IMMUTABLE'),
            sum(1 for e in t['env'] if e['cls'] == 'CONCRETE'), sum(1 for r in obs_rows if r['cls'] in BAD),
            '' if t['complete'] else '  (INCOMPLETE: lower bound)'))
        for cl in t['calls']:
            print('  call %-64s sender=%s%s' % (cl['label'][:64], cl['sender'], '  (view)' if cl['view'] else ''))
        for s_ in t['stores']:
            print('  vm.store %s.%s := %s   %s' % (s_['owner'], s_['slot'], s_['value'][:110], s_['at']))
        for title, rows in (('reads by the calls under test', main_rows), ('reads by view calls (observers)', obs_rows)):
            rows = [r for r in rows if r['cls'] in show]
            if not rows:
                continue
            print('  -- %s' % title)
            last = None
            for r in sorted(rows, key=lambda r: (r['ctx'], ORDER.index(r['cls']), r['slot'])):
                if r['ctx'] != last:
                    print('   in %s' % r['ctx'][:100])
                    last = r['ctx']
                if r['cls'] == 'SYMBOLIC':
                    extra = 'from ' + ','.join(r['deps'])
                elif r['cls'] == 'CONCRETE':
                    extra = 'setUp value (never written by the test)'
                elif r['cls'] in ('PARTIAL', 'MAY-ALIAS'):
                    extra = ' ; '.join(r['value'])[:170]
                elif r['cls'] == 'FIXED':
                    extra = '= ' + ' ; '.join(r['value'])[:120]
                else:
                    extra = ' ; '.join(r['value'])[:120]
                print('    %-10s %-44s %s   [%s]' % (r['cls'], r['slot'][:44], extra, ', '.join(r['read_at'])[:70]))
        for e in t['env']:
            print('    %-10s %-44s %s   [%s]' % ('ENV-' + e['cls'], e['name'], ' ; '.join(e['value'])[:60], ', '.join(e['read_at'])[:60]))
        for p in t['pins']:
            print('  PIN (%s) %s  %s' % p)
        for u in t['unresolved']:
            print('  UNRESOLVED ' + u)
        for n in t['notes']:
            print('  NOTE ' + n)


if __name__ == '__main__':
    main()

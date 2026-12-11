# symcheck

Find the state an [hevm](https://github.com/ethereum/hevm) `prove_` test **forgot to make symbolic**.

hevm's `test` mode starts every proof from the *concrete* state that `setUp()` leaves behind. A
storage slot becomes symbolic only if the test writes a symbolic value into it (`vm.store` of a
test argument). Every slot the contract reads that the test did not write keeps its one setUp
value, and the proof then holds only for that value. Nothing warns you: hevm reports `[PASS]`.

```solidity
function prove_transfer(uint256 fromBal, uint256 amount) public {
    vm.store(address(token), balanceSlot(CAROL), bytes32(fromBal));
    // forgot balanceOf[BOB]: it is 0 (its setUp value) on every path hevm explores
    vm.prank(CAROL);
    token.transfer(BOB, amount);
    ...
}
```

For every `prove_` test, symcheck lists each storage slot and environment value (`block.timestamp`,
`chainid`, ...) that the calls under test read, and says whether the test made it symbolic:

```
VaultSpecs.prove_bug_transfer_forgotReceiver  [CHECK]  concrete=2 ...
    CONCRETE   Vault.paused        setUp value (never written by the test)   [src/Vault.sol:62]
    CONCRETE   balanceOf[BOB]      setUp value (never written by the test)   [src/Vault.sol:64]
    SYMBOLIC   balanceOf[CAROL]    from fromBal                              [src/Vault.sol:63]
```

It is meant for a person reviewing a proof suite: a CONCRETE read is not necessarily a bug (a
fixed deployment parameter may be intended), but it is a decision someone should have made on
purpose.

## How it works

Two independent halves that check each other.

**Static** (`symcheck/symcheck.py`, built on [Slither](https://github.com/crytic/slither)). An
abstract interpreter over SlithIR runs each test body and every call it makes into contracts, with
one storage model shared by the test and the contracts:

* `vm.store(target, slot, value)` writes a term over the test's arguments; the contracts' own
  `SSTORE`s write their value terms; a read of a cell nobody wrote is the setUp value.
* Slots are terms: mapping keys, nested mappings, arrays, packed fields, structs, ERC-7201
  namespaces (`$.slot := CONST`), and assembly `sload`/`sstore`/`keccak256` over a byte-exact
  memory model (so Solady-style slots built with unaligned `mstore`s match the test's
  `abi.encodePacked` formula).
* Branches are joined at post-dominators (values become `phi` terms that carry the condition),
  constant loops are unrolled, symbolic loops widened, internal/library calls inlined, calls by
  `abi.encodeCall` / `encodeWithSelector` / `encodeWithSignature` resolved, and assembly
  `delegatecall` forwarding to a linked library followed.

**Dynamic** (`symcheck/symdyn.py`, no Slither). It generates a Foundry wrapper per spec contract
that fuzzes each `prove_` test with `vm.startDebugTraceRecording` and dumps every `SLOAD`, `SSTORE`,
`KECCAK256`, call and environment opcode. For each `SLOAD` inside a call from the test, it finds
who wrote that slot last: nobody (the setUp value), the test's `vm.store`, or the contract.
Reverted frames are rolled back. Then it evaluates every static slot term with that run's
concrete arguments and matches the real slot numbers.

Static sees all paths but may over-approximate. Dynamic sees only executed paths but is exact on
them. Any read on which they differ is listed as `DISAGREE`.

## Classes

| class | meaning |
|---|---|
| **CONCRETE** | the test never wrote this slot: hevm uses the one value `setUp()` left there |
| **MAY-ALIAS** | the setUp value, unless the key happens to equal a key the test wrote |
| **PARTIAL** | written by the test on some paths only; the setUp value on the others |
| **UNRESOLVED** | the tool could not compute the slot or the callee: check by hand |
| **IMMUTABLE** | in the bytecode: `vm.store` cannot make it symbolic |
| FIXED | written with a value that depends on no test argument |
| SYMBOLIC | depends on the listed test arguments |

Environment reads are `ENV-CONCRETE` unless the test set them from an argument (`vm.warp(t)`).
Reads by `view` calls the test makes after the call under test (to check the result) are
listed separately as *observers*.

A test is `OK` when every read of the calls under test is SYMBOLIC or FIXED and no environment
value is concrete, `CHECK` otherwise, and `INCOMPLETE` when the analysis hit a limit (then the
list is a lower bound, never a clean bill).

## Install

```sh
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
```

You also need a `solc` binary matching your contracts (for example through
[solc-select](https://github.com/crytic/solc-select)), and Foundry recent enough to have
`vm.startDebugTraceRecording` (tested with forge 1.10).

## Use

From the root of a Foundry project:

```sh
/path/to/symcheck/scripts/symcheck.sh --specs test --solc "$(which solc)" --runs 128
```

Add `fs_permissions = [{ access = "read-write", path = "./symcheck-out" }]` to the Foundry profile
first: the dynamic run writes its traces there. Results are written to `./symcheck-out`:

* `static.txt`: per test, the calls, the test's writes, and every read with its class;
* `report.md`: static and dynamic merged, with a summary table;
* `compare.txt`: every static verdict next to what the EVM did (`agree`, `weak`, `DISAGREE`).

Options: `--match NAME` (some tests only), `--static-only`, `--profile P`, and `--probe`. With
`--probe`, each `setUp` is run once and the contract code behind every test variable is identified
by its function selectors (looking through clones and proxies). Use it when a variable is typed as
an interface, or holds a clone of a different implementation than its declared type. Without
`--probe`, such calls are reported as UNRESOLVED.

The two halves can also be run separately. See `python symcheck/symcheck.py -h` and
`python symcheck/symdyn.py -h`. `symcheck/symserve.py` keeps a large project loaded in Slither
between runs while you work on the tool.

## Example

`examples/minimal` holds a token with mappings, an assembly owner slot and an ERC-7201 namespace,
two complete specs and three specs that each forget something on purpose:

```sh
cd examples/minimal
forge install foundry-rs/forge-std --no-git   # or: git submodule add ...
../../scripts/symcheck.sh --solc "$(which solc)" --runs 256
```

Expected: `prove_transfer` and `prove_mint` are OK. The `prove_bug_*` tests are CHECK, with
exactly the forgotten slots CONCRETE. The cross-check reports `DISAGREE=0`. hevm passes all
five tests.

Unit tests of the slot/term model: `python tests/test_terms.py`.

## Limits

* Dynamic results cover executed paths only; static results over-approximate reachability (a
  read behind an always-failing `require` is still listed).
* Slots are compared as terms. Two *different* symbolic keys that hevm may still make equal are
  reported as MAY-ALIAS rather than proven distinct.
* Calls to code the analysis cannot see are UNRESOLVED and never silently skipped: interfaces
  without `--probe`, assembly `call`s, and contracts deployed inside the test.
* Nested symbolic loops are widened once, and a per-test time limit (`--time-limit`) marks long
  analyses INCOMPLETE.
* `bytesN` with N < 32 in `abi.encodePacked`, and dynamic `bytes`/`string` mapping keys, are not
  modelled (UNRESOLVED).
* Slither's lowering of Yul `sload(CONSTANT)` drops the read. symcheck patches that at import
  time, and refuses to run on a Slither version where the patch does not apply.

#!/usr/bin/env bash
# symcheck.sh: find storage and environment values an hevm prove_ test forgot to make symbolic.
# Run from the root of a Foundry project.
#
#   symcheck.sh [--specs DIR] [--solc PATH] [--runs N] [--match NAME] [--profile P]
#               [--probe] [--static-only] [--keep-wrappers]
#
#   --specs DIR      where the prove_ tests live (default: test). Every .sol file under it that
#                    declares a prove_ function is analysed.
#   --solc PATH      solc binary matching the project's pragma (default: solc on PATH)
#   --runs N         fuzz runs per test for the dynamic cross-check (default: 64)
#   --match NAME     only tests whose name contains NAME
#   --profile P      FOUNDRY_PROFILE for the dynamic run
#   --probe          first run each setUp once and record which contract's code is behind each
#                    test variable (needed when variables hold clones/proxies or are typed as
#                    interfaces); the static analysis then follows the real implementation
#   --static-only    skip the dynamic cross-check
#
# Output in ./symcheck-out: static.txt (per test), report.md (static + dynamic merged),
# compare.txt (every static verdict against what the EVM did). The dynamic run needs
#   fs_permissions = [{ access = "read-write", path = "./symcheck-out" }]
# in the profile it uses.
set -euo pipefail
HERE=$(cd "$(dirname "$0")/.." && pwd)
PY=${PYTHON:-python3}
SPECS=test; SOLC=$(command -v solc || true); RUNS=64; MATCH=; PROFILE=${FOUNDRY_PROFILE:-default}
PROBE=0; STATIC_ONLY=0; KEEP=0
while [ $# -gt 0 ]; do
  case $1 in
    --specs) SPECS=$2; shift 2 ;;
    --solc) SOLC=$2; shift 2 ;;
    --runs) RUNS=$2; shift 2 ;;
    --match) MATCH=$2; shift 2 ;;
    --profile) PROFILE=$2; shift 2 ;;
    --probe) PROBE=1; shift ;;
    --static-only) STATIC_ONLY=1; shift ;;
    --keep-wrappers) KEEP=1; shift ;;
    -h|--help) sed -n 2,24p "$0"; exit 0 ;;
    *) echo "unknown option $1" >&2; exit 2 ;;
  esac
done
[ -n "$SOLC" ] || { echo "no solc: pass --solc PATH" >&2; exit 2; }
export FOUNDRY_PROFILE=$PROFILE
OUT=$PWD/symcheck-out
WRAP=$SPECS/symdyn
mkdir -p "$OUT"
rm -rf "$WRAP"
trap '[ $KEEP = 1 ] || rm -rf "$WRAP"' EXIT

# 1. one file importing every spec (Slither compiles it with solc directly)
{
  echo "// SPDX-License-Identifier: MIT"
  echo "pragma solidity >=0.8.0;"
  grep -rlE "function prove_" --include=*.sol "$SPECS" | sort | sed 's|^|import "./|; s|$|";|'
} > _SymAll.sol
forge remappings > "$OUT/remappings.txt"

static() {  # static [bindings]
  "$PY" "$HERE/symcheck/symcheck.py" _SymAll.sol --solc "$SOLC" --remappings "$OUT/remappings.txt" \
    --allow-paths . --solc-args "--base-path ." --json "$OUT/static.json" ${MATCH:+--match "$MATCH"} \
    ${1:+--bindings "$1"} > "$OUT/static.txt" 2> "$OUT/static.err" ||
    { tail -20 "$OUT/static.err" >&2; echo "static analysis failed (see $OUT/static.err)" >&2; exit 1; }
}

echo "== static analysis"
static
if [ $PROBE = 1 ]; then
  echo "== probe: code behind each test variable after setUp"
  rm -rf "$OUT/probe"
  "$PY" "$HERE/symcheck/symdyn.py" probe --static "$OUT/static.json" --outdir "$WRAP" --logdir "$OUT/probe"
  forge test --match-path "$WRAP/*" --match-test test_symprobe > "$OUT/probe-forge.txt" 2>&1 ||
    { grep -E "^\[FAIL|Error" "$OUT/probe-forge.txt" | head >&2; echo "probe failed" >&2; exit 1; }
  "$PY" "$HERE/symcheck/symdyn.py" bind --static "$OUT/static.json" --logdir "$OUT/probe" --out "$OUT/bindings.json"
  rm -rf "$WRAP"
  static "$OUT/bindings.json"
fi
grep -E "^\S+\.\S+  \[" "$OUT/static.txt" | sed -E 's/^\S+  \[([A-Z: ]+)\].*/\1/' | sort | uniq -c
[ $STATIC_ONLY = 1 ] && { echo "static results: $OUT/static.txt"; exit 0; }

echo "== dynamic cross-check ($RUNS fuzz runs per test)"
rm -rf "$OUT/traces"
"$PY" "$HERE/symcheck/symdyn.py" gen --static "$OUT/static.json" --outdir "$WRAP" --logdir "$OUT/traces" ${MATCH:+--match "$MATCH"} > /dev/null
forge test --match-path "$WRAP/*" --fuzz-runs "$RUNS" -vvv > "$OUT/dynamic-forge.txt" 2>&1 || true
if ! grep -q "^\[PASS\]" "$OUT/dynamic-forge.txt"; then
  grep -E "Error|error\[" -A5 "$OUT/dynamic-forge.txt" | head -30 >&2; echo "dynamic run failed (see $OUT/dynamic-forge.txt)" >&2; exit 1
fi
"$PY" "$HERE/symcheck/symdyn.py" analyze --static "$OUT/static.json" --logdir "$OUT/traces" ${MATCH:+--match "$MATCH"} \
  --report "$OUT/report.md" > "$OUT/compare.txt"
tail -1 "$OUT/compare.txt"
echo "report: $OUT/report.md"

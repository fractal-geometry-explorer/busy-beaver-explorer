#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Digits.lean Rules.lean HaltPred.lean D1Variants.lean Overflow.lean \
  Calls.lean CallsRun.lean LazyCalls.lean LazyRun.lean

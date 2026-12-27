#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
# MapFar.lean evaluates with compiled code; the long run MapFarther.lean is checked by check_far.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Bounce.lean ListRules.lean ListMap.lean NormalForm.lean MapRun.lean RareHalts.lean
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Bounce.lean ListRules.lean ListMap.lean NormalForm.lean MapRun.lean" MapFar.lean

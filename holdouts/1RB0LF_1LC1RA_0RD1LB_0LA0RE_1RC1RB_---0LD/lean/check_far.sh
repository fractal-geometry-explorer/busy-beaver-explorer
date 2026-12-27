#!/bin/bash
# Check the long run MapFarther.lean (about seven minutes) with compiled code. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Bounce.lean ListRules.lean ListMap.lean NormalForm.lean MapRun.lean" MapFarther.lean

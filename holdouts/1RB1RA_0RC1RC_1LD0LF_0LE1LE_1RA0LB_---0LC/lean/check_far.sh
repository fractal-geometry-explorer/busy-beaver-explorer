#!/bin/bash
# Check the third epoch (FourthRun.lean) with compiled code. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean DMRules.lean DMMap.lean Epoch.lean Fourth.lean" FourthRun.lean

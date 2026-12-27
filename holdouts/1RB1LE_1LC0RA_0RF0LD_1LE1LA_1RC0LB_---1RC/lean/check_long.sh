#!/bin/bash
# Check the long run (LongBound.lean) with compiled code. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean DMRules.lean DMMap.lean Levels.lean LongRun.lean" LongBound.lean

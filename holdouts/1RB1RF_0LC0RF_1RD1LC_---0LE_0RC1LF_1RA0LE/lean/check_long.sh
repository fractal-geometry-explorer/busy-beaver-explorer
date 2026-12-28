#!/bin/bash
# The long run of the frame map with exact step counts and whole sweeps (Long.lean, 6.3·10^25 steps), with compiled
# code loaded for native_decide (tools/lean/check_native.sh). About 14 minutes of evaluation, after a few minutes of compiling.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Pieces.lean Norm.lean Phases.lean Sweep.lean Cost.lean" Long.lean

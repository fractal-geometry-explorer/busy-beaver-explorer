#!/bin/bash
# The long run of the frame map with exact step counts, whole sweeps and zigzags (Long.lean, 5.2·10^25 steps), with
# compiled code loaded for native_decide (tools/lean/check_native.sh). About 15 minutes of evaluation, after a few
# minutes of compiling.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Pieces.lean Norm.lean Phases.lean Jump.lean Cost.lean" Long.lean

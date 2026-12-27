#!/bin/bash
# The long run of the proved map (RoundsLong.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): 2^29 rounds, no halt in 10^189,076,000 steps.  About 2 minutes, 1 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Macro.lean Reduction.lean RoundsFast.lean RoundsNum.lean" RoundsLong.lean

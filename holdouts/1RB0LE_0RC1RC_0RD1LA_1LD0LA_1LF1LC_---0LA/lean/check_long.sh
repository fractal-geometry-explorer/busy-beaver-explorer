#!/bin/bash
# The long run of the proved map (DigitLong.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): 80,000 turns, no halt in 10^14,700 steps.  About 6 minutes, 0.6 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean DMRules.lean DMMap.lean DigitFast.lean DigitNum.lean" DigitLong.lean

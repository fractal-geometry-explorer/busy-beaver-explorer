#!/bin/bash
# The long run of the proved epoch map (EpochLong.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): 2^24 epochs, no halt in 10^13,352,000 steps.  About 2 minutes, 4.3 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Epoch.lean Reset.lean EpochFast.lean EpochRun.lean" EpochLong.lean

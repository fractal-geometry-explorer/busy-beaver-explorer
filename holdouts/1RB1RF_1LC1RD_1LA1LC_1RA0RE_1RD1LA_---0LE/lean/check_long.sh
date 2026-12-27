#!/bin/bash
# The long runs of the proved epoch map (EpochLong.lean: 2^25 epochs, no halt in 10^11,817,000 steps; 2^23 epochs in
# step with the twin), with compiled code loaded for native_decide (tools/lean/check_native.sh).  About 3 minutes and
# 7 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rounds.lean EpochMap.lean Twin.lean EpochRun.lean" EpochLong.lean

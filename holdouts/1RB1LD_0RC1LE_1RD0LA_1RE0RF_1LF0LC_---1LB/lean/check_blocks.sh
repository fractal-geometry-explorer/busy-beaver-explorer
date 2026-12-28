#!/bin/bash
# The long run of the block map (BlockLong.lean, 10^100000 steps), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).  About 3 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean BlockMap.lean BlockRules.lean BlockRun.lean" BlockLong.lean

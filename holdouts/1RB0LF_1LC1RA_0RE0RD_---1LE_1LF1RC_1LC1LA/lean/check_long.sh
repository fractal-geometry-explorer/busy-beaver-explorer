#!/bin/bash
# The long run of the closed reset map (ClosedLong.lean: 2,500,000 resets, no halt in 10^585,000 steps), with compiled
# code loaded for native_decide (tools/lean/check_native.sh).  About 5 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Leaves.lean Reset.lean ClosedMap.lean ClosedRun.lean" ClosedLong.lean

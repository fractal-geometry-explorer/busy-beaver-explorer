#!/bin/bash
# The long run of the left-end map in leaps (LeapLong.lean: 7,000,003 leaps, no halt in 10^269,000 steps), with compiled
# code loaded for native_decide (tools/lean/check_native.sh).  About 6 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean MapRules.lean Map.lean Leap.lean LeapRun.lean" LeapLong.lean

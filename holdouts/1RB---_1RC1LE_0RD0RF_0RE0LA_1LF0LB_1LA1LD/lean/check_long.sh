#!/bin/bash
# The long run of the sample map in leaps (LeapLong.lean: 5,000,009 leaps, no halt in 10^216,000 steps), with compiled
# code loaded for native_decide (tools/lean/check_native.sh).  About 3.5 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean CRule.lean MapThm.lean Chain.lean Early.lean Leap.lean LeapRun.lean" LeapLong.lean

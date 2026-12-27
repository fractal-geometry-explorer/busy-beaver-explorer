#!/bin/bash
# The long run of the proved map (MapLong.lean), with compiled code loaded for native_decide
# (tools/lean/check_native.sh): 2^29 E-steps, no halt in 10^134,151,000 steps.  About 5 minutes, 1 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Map.lean Orbit.lean MapFast.lean MapNum.lean" MapLong.lean

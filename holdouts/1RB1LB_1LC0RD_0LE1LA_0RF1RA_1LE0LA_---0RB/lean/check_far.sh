#!/bin/bash
# The long run (no halt in 10^14 steps) with compiled code, about 14 minutes. Not part of check.sh. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Xor.lean Trip.lean Cut.lean WholeTrip.lean FastTrips.lean" FarRun.lean

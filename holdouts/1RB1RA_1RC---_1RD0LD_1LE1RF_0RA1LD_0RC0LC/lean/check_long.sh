#!/bin/bash
# Check the long run (LongBound.lean) with compiled code, about 6 minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean TripMap.lean QueueRun.lean" LongBound.lean

#!/bin/bash
# Check the long run (LongBound.lean) with compiled code, about 7 minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "SymRuns.lean WindowLaps.lean Machine.lean Lap.lean LongRun.lean" LongBound.lean

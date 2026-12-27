#!/bin/bash
# Check the long runs (LongBound.lean) with compiled code. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean RoundLaw.lean OverflowLaw.lean SixLaw.lean EightLaw.lean Cycle.lean FastCycle.lean" LongBound.lean

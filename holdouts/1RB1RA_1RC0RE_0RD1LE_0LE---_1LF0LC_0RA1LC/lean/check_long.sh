#!/bin/bash
# Check the run of 10^100 steps (LongFronts.lean) with compiled code (some minutes). LEAN, LEANLIB as for tools/lean/check.sh.
# The other files are checked by check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Words.lean Fronts.lean" LongFronts.lean

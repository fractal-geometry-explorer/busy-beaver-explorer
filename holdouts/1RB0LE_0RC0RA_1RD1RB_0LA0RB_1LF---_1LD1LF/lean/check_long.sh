#!/bin/bash
# The long native_decide run of this machine (about 3 minutes): Bound.lean, with compiled code loaded.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Route.lean Transducers.lean SweepRule.lean SweepBound.lean" Bound.lean

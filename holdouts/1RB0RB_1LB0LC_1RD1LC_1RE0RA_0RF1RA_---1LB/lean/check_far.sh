#!/bin/bash
# A long run of the sequence with compiled code (FarLong.lean, about 15 minutes): no halt in the first 2^330000000 - 4 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Steps.lean Map.lean Bound.lean Doucette.lean Far.lean" FarLong.lean

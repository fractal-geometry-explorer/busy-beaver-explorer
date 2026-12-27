#!/bin/bash
# The fast run to 10^17 steps (FoldFar.lean, about 25 minutes), with compiled code loaded.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Fold.lean FoldWord.lean FoldTrip.lean FoldMany.lean" FoldFar.lean

#!/bin/bash
# The single tapes from blank tape up to 5.6 * 10^9 cells, 10^28 steps (TrunkFar.lean): about 7 minutes on 4 cores, with compiled code loaded.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean BPieces.lean Blocks.lean Window.lean Trunk.lean" TrunkFar.lean

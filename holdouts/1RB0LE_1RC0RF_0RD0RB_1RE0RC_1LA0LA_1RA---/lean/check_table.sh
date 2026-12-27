#!/bin/bash
# The closed table of the leftmost word (LeftTable.lean, about three minutes) and the count of blocks (BlockCount.lean, half a minute, 4 GB).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Gadgets.lean Macro.lean CycleMap.lean Walls.lean LeftTable.lean WayBack.lean GapBound.lean BlockTable.lean BlockCount.lean Fitted.lean

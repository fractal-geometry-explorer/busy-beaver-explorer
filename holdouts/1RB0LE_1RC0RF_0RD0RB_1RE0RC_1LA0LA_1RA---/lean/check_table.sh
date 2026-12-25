#!/bin/bash
# The closed table of the leftmost word (LeftTable.lean), checked by the kernel: about three minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Gadgets.lean Macro.lean CycleMap.lean Walls.lean LeftTable.lean

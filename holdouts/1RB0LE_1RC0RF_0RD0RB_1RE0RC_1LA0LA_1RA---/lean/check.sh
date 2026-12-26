#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Gadgets.lean Macro.lean CycleMap.lean Walls.lean Short.lean WayBack.lean GapBound.lean VisitRules.lean

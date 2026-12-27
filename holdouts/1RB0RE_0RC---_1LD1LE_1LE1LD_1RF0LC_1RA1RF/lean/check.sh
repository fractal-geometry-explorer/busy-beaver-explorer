#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Blocks.lean Route.lean Pascal.lean Lucas.lean Absorb.lean Wall.lean Crossing.lean End.lean Race.lean Window.lean Shift.lean Turns.lean Swp.lean JumpT.lean FoldT.lean JumpX.lean Far.lean LongRun.lean

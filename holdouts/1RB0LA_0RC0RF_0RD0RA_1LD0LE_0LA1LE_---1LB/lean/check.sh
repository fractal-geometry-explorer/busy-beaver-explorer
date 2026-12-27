#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Templates.lean Round.lean Pieces.lean Cases.lean Frames.lean Atm.lean AtmFast.lean AtmSteps.lean RoundMap.lean RoundDeep.lean Eden.lean Cross4.lean Scale.lean Drop.lean Trap.lean

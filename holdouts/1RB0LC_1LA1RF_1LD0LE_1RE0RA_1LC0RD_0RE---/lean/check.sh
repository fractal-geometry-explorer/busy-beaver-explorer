#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean WalkRules.lean Walk.lean MoverRules.lean Movers.lean Collisions.lean ZList.lean BlockTail.lean Kinds.lean Copy.lean Drain.lean Nest.lean Unnest.lean Bottom.lean FuelGap.lean Boundary.lean Cases.lean NextAny.lean StartCover.lean

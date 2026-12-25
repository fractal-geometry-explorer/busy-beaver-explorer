#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Sweeps.lean Collision.lean Particles.lean Seed.lean Units.lean OneUnit.lean PairBase.lean PairShapes.lean PairRule.lean Stretch.lean Apart.lean Moves.lean Groups.lean Near.lean

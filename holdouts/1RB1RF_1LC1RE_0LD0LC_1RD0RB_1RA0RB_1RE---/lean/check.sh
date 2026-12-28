#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Macro.lean Transients.lean Collide.lean Abstract.lean CollideQ.lean Full.lean Sim.lean Bound.lean XRules.lean XMap.lean XRace.lean Cascade.lean Long.lean RoundMap.lean RoundMapCheck.lean Queue.lean

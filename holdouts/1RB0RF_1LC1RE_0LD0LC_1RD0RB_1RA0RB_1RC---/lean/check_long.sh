#!/bin/bash
# A long run of the map with compiled code (LongRun.lean, about 18 minutes): no halt in the first 2^1000000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Macro.lean Transients.lean Collide.lean Abstract.lean CollideQ.lean Full.lean Sim.lean XRules.lean XMap.lean Long.lean" LongRun.lean

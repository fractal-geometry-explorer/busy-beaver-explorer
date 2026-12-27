#!/bin/bash
# A long run of the map with compiled code (LongRun.lean, about 25 minutes): no halt in the first 2^118000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Macro.lean Transients.lean Collide.lean Abstract.lean CollideQ.lean Full.lean Sim.lean XRules_1.lean XRules_2.lean XRules_3.lean XRules_4.lean XRules_5.lean XRules_6.lean XRules_7.lean XRules.lean XRules2_1.lean XRules2_2.lean XRules2_3.lean XRules2_4.lean XRules2_5.lean XRules2_6.lean XRules2_7.lean XRules2.lean XMap_1.lean XMap_2.lean XMap.lean Long.lean" LongRun.lean

#!/bin/bash
# The long run of the proved round map (OrbitLong.lean: 2^28 rounds, no halt in 10^67,075,000 steps), with compiled code
# loaded for native_decide (tools/lean/check_native.sh).  About 5 minutes, 4 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Round.lean Zone.lean Reduction.lean ReductionU.lean ZoneSafeCore.lean ZoneSafeStep.lean ZoneCert.lean ZoneSafe.lean OrbitFast.lean OrbitTails.lean OrbitRun.lean" OrbitLong.lean

#!/bin/bash
# Two long runs, with compiled code loaded for native_decide (tools/lean/check_native.sh): the checked accelerated
# simulator (RSimLong.lean, 10^20000 steps; RSimRun.lean is compiled with the machine so that the run is specialized to
# it, written by holdouts/rsim_deep.py), and the walk (PlaneLong.lean).  With a file name only that file, over the walk.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || ../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
../../../tools/lean/check_native.sh . "Machine.lean EvRules.lean EvBase.lean EvState.lean EvEvents.lean EvLeaves.lean EvIff.lean Plane.lean" ${1:-PlaneLong.lean}

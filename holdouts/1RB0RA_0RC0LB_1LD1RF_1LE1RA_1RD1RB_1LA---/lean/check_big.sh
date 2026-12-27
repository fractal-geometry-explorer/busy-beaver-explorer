#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^86 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
# the runs from blank tape reach the round starts of SameTable.lean (Reach.lean, up to 735 million steps, 75 s)
../../../tools/lean/check_native.sh . "Machine.lean TripRules.lean RoundMap.lean Rounds.lean SameTable.lean HardRules.lean Hard.lean MergeRules.lean Merge.lean AllRounds.lean" Reach.lean

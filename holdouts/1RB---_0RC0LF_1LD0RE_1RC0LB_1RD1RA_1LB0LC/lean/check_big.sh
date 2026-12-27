#!/bin/bash
# The long run on the queue of blocks (QueueBlank.lean, 10^25 steps for each of the three starts), with compiled code
# loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Refill.lean Conveyor.lean TripRules.lean Trip.lean Turns.lean TripRules2.lean Ext.lean End.lean Turn.lean TripRules3.lean Start.lean Round.lean RoundRun.lean CycleRules.lean Cycle.lean Queue.lean QueueRun.lean" QueueBlank.lean

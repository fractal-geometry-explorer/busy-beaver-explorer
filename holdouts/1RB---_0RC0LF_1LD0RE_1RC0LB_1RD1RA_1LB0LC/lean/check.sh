#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Refill.lean Conveyor.lean TripRules.lean Trip.lean Turns.lean TripRules2.lean Ext.lean End.lean Turn.lean TripRules3.lean Start.lean Round.lean RoundRun.lean RoundBlank.lean Sweep.lean Engine.lean EngineRun.lean Siblings.lean CycleRules.lean Cycle.lean Queue.lean QueueRun.lean LowReach.lean

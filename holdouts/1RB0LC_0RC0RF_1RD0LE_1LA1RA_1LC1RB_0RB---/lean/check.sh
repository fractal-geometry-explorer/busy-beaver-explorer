#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean P149506/Machine.lean Mirror.lean Turns.lean Rounds.lean Tick.lean Nest.lean Frontier.lean FrontierGate.lean Cycle.lean CounterMarker.lean Clears.lean Doubling.lean NestVisits.lean NestRun.lean StartForm.lean FrontD.lean RoundD.lean FrontLead.lean FrontPath.lean ChangeData.lean FrontChange.lean FarD.lean Walk.lean VanishData.lean Vanish.lean UsedUp.lean

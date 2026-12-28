#!/bin/bash
# No halt in the first 10^1020 steps from state D, and for the partner 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC
# (NestFarD.lean), with compiled code loaded: a few seconds after the modules.  Not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Tick.lean Nest.lean Frontier.lean FrontierGate.lean Cycle.lean CounterMarker.lean NestVisits.lean NestRun.lean StartForm.lean FrontD.lean RoundD.lean P149506/Machine.lean Mirror.lean" NestFarD.lean

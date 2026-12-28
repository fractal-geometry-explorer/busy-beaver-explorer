#!/bin/bash
# No halt in the first 10^6825 steps (NestFar.lean), with compiled code loaded: about 8 minutes.  Not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Tick.lean Nest.lean Frontier.lean FrontierGate.lean Cycle.lean CounterMarker.lean NestVisits.lean NestRun.lean StartForm.lean" NestFar.lean

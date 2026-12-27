#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^201000 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
# 2^27 phases by proved leaps (LeapRun.lean, 10^114345000 steps for the four machines of this table), about 7 minutes.
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean TailRules.lean Phase.lean TailPhase.lean Map.lean Twins.lean LocalRules.lean ModelRules.lean ModelRun.lean MapG.lean Adic.lean Leap.lean" LeapRun.lean

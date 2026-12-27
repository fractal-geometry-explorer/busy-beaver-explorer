#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^27700 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
# The run in blocks of phases (BlockJump.lean) through 218,230,194 phases, about 10^38,428,430 steps.
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Sweeps.lean Ends.lean Phase.lean Orbit.lean Counter.lean CounterPhase.lean Specials.lean SpecialPhase.lean Orbit2.lean BlockJump.lean" BlockRunNative.lean

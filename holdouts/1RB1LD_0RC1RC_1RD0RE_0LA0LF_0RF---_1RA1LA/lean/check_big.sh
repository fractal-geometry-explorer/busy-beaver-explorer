#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^17300 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
# Then the two evaluations with the proved round (Round.lean): the stack search with bound 160 and 200,000 rounds of the
# real run.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Phase.lean Round.lean Stack.lean RealRun.lean" Stack160.lean RealRunLong.lean

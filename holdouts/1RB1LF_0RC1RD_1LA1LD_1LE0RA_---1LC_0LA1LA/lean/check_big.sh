#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^39000 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
# The first 10^9 rounds by whole blocks (Blocks.lean): about 28 minutes, 1.2 GB of memory.
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Rounds.lean Small.lean Map.lean Blocks.lean" BlocksLong.lean

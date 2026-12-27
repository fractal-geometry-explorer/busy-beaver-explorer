#!/bin/bash
# The long run of the checked accelerated simulator (RSimLong.lean, 10^28800 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh); RSimRun.lean is compiled with the machine so that the run is
# specialized to it.  Written by holdouts/rsim_deep.py.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean RSimRun.lean" RSimLong.lean
# The first 10^9 rounds by whole blocks (Blocks.lean): about 25 minutes, 1.2 GB of memory.
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Pieces.lean Round.lean Blocks.lean" BlocksLong.lean

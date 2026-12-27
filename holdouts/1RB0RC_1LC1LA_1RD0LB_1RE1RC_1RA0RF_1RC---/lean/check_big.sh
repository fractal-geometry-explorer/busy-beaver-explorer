#!/bin/bash
# The long run of the trip game from the four starts (LongA, LongB, LongC, LongE), with compiled code loaded for
# native_decide (tools/lean/check_native.sh). About 20 minutes in all; name one start (A, B, C or E) to check only that.
set -e
cd "$(dirname "$0")"
files="LongA.lean LongB.lean LongC.lean LongE.lean"
if [ -n "$1" ]; then files="Long$1.lean"; fi
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Law.lean Reader.lean Trips.lean OneStop.lean Count.lean LongGame.lean" $files

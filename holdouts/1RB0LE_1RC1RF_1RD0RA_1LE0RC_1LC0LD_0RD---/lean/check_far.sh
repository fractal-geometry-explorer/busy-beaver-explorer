#!/bin/bash
# The long runs of the twelve machines (FarRun1..4.lean, about 16 minutes one after the other), with compiled code loaded.
# The other files are checked by check.sh.  One argument (1 to 4) checks only that file.
set -e
cd "$(dirname "$0")"
RUNS="FarRun1.lean FarRun2.lean FarRun3.lean FarRun4.lean"
[ -n "$1" ] && RUNS="FarRun$1.lean"
../../../tools/lean/check_native.sh . "Cursor.lean Tokens.lean FarOps.lean FarMoves.lean Twelve.lean" $RUNS

#!/bin/bash
# No halt in the first 10^100,000,000 steps for each of the three machines with this table (13 minutes each), with compiled code loaded
# for native_decide (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- WalkRun.lean WalkRun1.lean WalkRun2.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Pass.lean Sweeps.lean StagePieces.lean Stage.lean Ladder.lean NestPieces.lean Nest.lean Rungs.lean NestFast.lean Walk.lean" "$@"

#!/bin/bash
# The long runs of the stack of 4/3 counters, 10^103,000 steps for each of the three machines with this table (about three
# minutes each), with compiled code loaded (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- NestLong.lean NestLong1.lean NestLong2.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Pass.lean Sweeps.lean StagePieces.lean Stage.lean Ladder.lean NestPieces.lean Nest.lean Rungs.lean NestFast.lean" "$@"

#!/bin/bash
# The long runs of the stack of 3/2 counters, 10^200,000 steps for each of the three machines with this table (about two
# minutes each), with compiled code loaded (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- NestLong.lean NestLong1.lean NestLong2.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean VisitRules.lean Sweeps.lean Stage.lean Ladder.lean Nest.lean Rungs.lean NestFast.lean" "$@"

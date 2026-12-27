#!/bin/bash
# The long runs of the integer model, 10^528,000 steps for each of the three machines with this table (about nine minutes
# each), with compiled code loaded (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- ModelLong.lean ModelLongB.lean ModelLongC.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Sweeps.lean Zone.lean Reduction.lean StackDefs.lean StackRules.lean Stack.lean Pile.lean Model.lean Siblings.lean ModelFar.lean" "$@"

#!/bin/bash
# No halt in the first 10^100,000,000 steps for each of the three machines with this table (6 minutes each): many steps of the integer
# model at once, with compiled code loaded (tools/lean/check_native.sh).  With arguments, only the files named.
set -e
cd "$(dirname "$0")"
[ $# -gt 0 ] || set -- WalkRun.lean WalkRunB.lean WalkRunC.lean
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Sweeps.lean Zone.lean Reduction.lean StackDefs.lean StackRules.lean Stack.lean Pile.lean Model.lean Siblings.lean ModelFar.lean Walk.lean" "$@"

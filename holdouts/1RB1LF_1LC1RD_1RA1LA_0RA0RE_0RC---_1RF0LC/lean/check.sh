#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Sweeps.lean Zone.lean Reduction.lean StackDefs.lean StackRules.lean Stack.lean Pile.lean Model.lean Closed.lean Halting.lean Siblings.lean ModelFar.lean Walk.lean

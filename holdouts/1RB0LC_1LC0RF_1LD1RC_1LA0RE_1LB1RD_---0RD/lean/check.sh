#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean Sweep.lean Bulk.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Halt.lean Rules.lean Route.lean Sweep.lean Bulk.lean Untouched.lean ListProg.lean OneBlock.lean Far.lean Fold.lean FoldWord.lean FoldTrip.lean FoldMany.lean

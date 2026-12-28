#!/bin/bash
# Check the two long runs of the two-stack form (Stacks.lean) with compiled code loaded: StacksRun.lean for this
# machine, StacksRunD.lean for the same table started in state D.  About 15 minutes each on 4 cores, so not part of
# check.sh.  LEAN, LEANLIB as for tools/lean/check.sh.  With an argument (A or D) only that one is checked.
# The way points (13 minutes each; Lean does not trust them):
#   gcc -O3 -march=native -o stacks c/stacks.c
#   ./stacks 2e9 87 A > lean/StacksData.lean && ./stacks 2e9 87 D > lean/StacksDataD.lean
set -e
cd "$(dirname "$0")"
BASE="Machine.lean Pass.lean Macro.lean Stacks.lean"
if [ "$1" != D ]; then ../../tools/lean/check_native.sh . "$BASE StacksData.lean" StacksRun.lean; fi
if [ "$1" != A ]; then ../../tools/lean/check_native.sh . "$BASE StacksDataD.lean" StacksRunD.lean; fi

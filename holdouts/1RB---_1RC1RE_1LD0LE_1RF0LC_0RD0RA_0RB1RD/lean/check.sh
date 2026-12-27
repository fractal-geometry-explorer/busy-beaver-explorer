#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Phase.lean Table.lean StackRules.lean Stack.lean Twins.lean StackTime.lean Epochs.lean LongKernel.lean

#!/bin/bash
# The compiled-evaluation halting-time bounds (StackTimeNative.lean, EpochsRun.lean; about 10 minutes together), with the stack map's code compiled and loaded
# for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Phase.lean Table.lean StackRules.lean Stack.lean Twins.lean StackTime.lean Epochs.lean" StackTimeNative.lean EpochsRun.lean

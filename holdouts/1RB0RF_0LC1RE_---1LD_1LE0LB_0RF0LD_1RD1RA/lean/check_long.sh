#!/bin/bash
# The long run (FarLong.lean, 10^300,000 steps, about nine minutes) with compiled code loaded (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Macro.lean StackRules.lean Stack.lean Sweep.lean Orbit.lean Far.lean" FarLong.lean

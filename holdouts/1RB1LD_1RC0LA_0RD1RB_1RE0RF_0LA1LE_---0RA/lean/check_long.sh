#!/bin/bash
# The long runs of the engine of Fast.lean, with compiled code loaded for native_decide (tools/lean/check_native.sh):
# CalmLong.lean (the three pairs up to their events, 90 s) and FastLong.lean (table H from its three starts, 13 minutes).
set -e
cd "$(dirname "$0")"
./mkcalm.sh
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Levels.lean Macro.lean Calls.lean Engine.lean Fast.lean Far.lean StepPairs.lean CalmMachine.lean CalmRules.lean CalmLevels.lean CalmMacro.lean CalmCalls.lean CalmEngine.lean CalmFast.lean CalmFar.lean CalmPair.lean" ${@:-CalmLong.lean FastLong.lean}

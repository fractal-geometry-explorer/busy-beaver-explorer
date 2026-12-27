#!/bin/bash
# The long run of the third pair of StepPairs.lean (CalmLong.lean: 6,000,000 moves of the engine), with compiled code
# loaded for native_decide (tools/lean/check_native.sh).  About 10 minutes.
set -e
cd "$(dirname "$0")"
./mkcalm.sh
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Levels.lean Macro.lean Calls.lean Engine.lean StepPairs.lean CalmMachine.lean CalmRules.lean CalmLevels.lean CalmMacro.lean CalmCalls.lean CalmEngine.lean CalmPair.lean" CalmLong.lean

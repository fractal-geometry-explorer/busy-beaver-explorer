#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
# mkcalm.sh writes the engine files for the stopped table first.  CalmRun.lean is most of the time (3 minutes).
set -e
cd "$(dirname "$0")"
./mkcalm.sh
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Levels.lean Macro.lean Calls.lean Engine.lean EngineRun.lean Siblings.lean StepPairs.lean \
  CalmMachine.lean CalmRules.lean CalmLevels.lean CalmMacro.lean CalmCalls.lean CalmEngine.lean Fast.lean Far.lean \
  CalmFast.lean CalmFar.lean CalmPair.lean Partner.lean PartnerE.lean CalmRun.lean

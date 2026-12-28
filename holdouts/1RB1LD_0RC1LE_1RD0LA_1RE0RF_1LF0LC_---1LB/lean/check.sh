#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean VisitRules.lean Untouched.lean CrossRun.lean VRule.lean FrontRows0.lean FrontRows1.lean FrontRows2.lean FrontRows3.lean FrontSteps.lean CountRun.lean BlockMap.lean BlockRules.lean BlockRun.lean StackCases.lean StackRuns.lean StackSteps.lean StackBack.lean

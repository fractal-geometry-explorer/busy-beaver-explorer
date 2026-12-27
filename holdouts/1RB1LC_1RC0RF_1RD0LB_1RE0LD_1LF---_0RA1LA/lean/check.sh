#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Periods.lean ResetRules.lean Resets.lean DeepMindMap.lean TailResetRules.lean BlankRun.lean Level2Run.lean NearEmptyRules.lean NearEmpty.lean Level3Rules.lean Level3.lean Walk.lean DigitMap.lean DigitClosed.lean

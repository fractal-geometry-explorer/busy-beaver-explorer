#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Pieces.lean Cases.lean Frames.lean Tokens.lean Jumps.lean Fast.lean FastRun.lean Runs.lean SafetyCert.lean SafetyCheck.lean Safety.lean Digits.lean LongEnd.lean

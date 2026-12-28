#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
# The long run (RowFar.lean) has its own script, check_big.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Untouched.lean ListRec.lean Signal.lean StepCount.lean RowRun.lean Drift.lean LeftEnd.lean Balance.lean Cancel.lean

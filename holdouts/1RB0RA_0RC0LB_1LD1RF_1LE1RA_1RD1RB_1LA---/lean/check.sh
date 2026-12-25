#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean VisitRules.lean TripRules.lean RoundMap.lean Rounds.lean SameTable.lean HardRules.lean Hard.lean MergeRules.lean Merge.lean ExactRules.lean Exact.lean AllRounds.lean

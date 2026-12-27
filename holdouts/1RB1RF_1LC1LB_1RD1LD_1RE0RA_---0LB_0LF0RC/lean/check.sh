#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Phase.lean HaltRule.lean Halt.lean EvRules.lean EvBase.lean EvState.lean EvEvents.lean EvLeaves.lean EvIff.lean Plane.lean PlaneRun.lean Ending.lean EndingRun.lean

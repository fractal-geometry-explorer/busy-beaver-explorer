#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean P54866/Machine.lean P54866/Sweep.lean P54866/Bulk.lean XorMirror.lean P54866/EndRules.lean EndMirror.lean P54866/EndReduce.lean P54866/EndRun.lean D1Tie.lean
# 10^13 steps by many round trips at once (tools/lean/TM/ParitySweep.lean); check_far.sh takes it to 10^18.
../../../tools/lean/check.sh . Machine.lean ParityRun.lean

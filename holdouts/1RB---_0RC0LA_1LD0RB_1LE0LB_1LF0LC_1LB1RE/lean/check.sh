#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean P139962/Machine.lean P139962/Sweep.lean P139962/Bulk.lean XorMirror.lean P139962/EndRules.lean EndMirror.lean P139962/EndReduce.lean P139962/EndRun.lean
# 10^13 steps by many round trips at once (tools/lean/TM/ParitySweep.lean); check_far.sh takes it to 10^18.
../../../tools/lean/check.sh . Machine.lean ParityRun.lean

#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh. Route.lean
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Route.lean Sweep.lean Bulk.lean Fuse.lean EndRules.lean EndReduce.lean EndHalt.lean EndRun.lean
# 10^13 steps by many round trips at once (tools/lean/TM/ParitySweep.lean); check_far.sh takes it to 10^18.
../../../tools/lean/check.sh . Machine.lean ParityRun.lean

#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Gaps.lean Sweeps.lean Drift.lean Glue.lean Cycle.lean WallCycle.lean Birth.lean Death.lean Death2.lean Death3.lean Zone.lean Death4.lean Zone2.lean Inner.lean Edge.lean Merge.lean OddEdge.lean OddIn.lean FirstPair.lean FirstPairIn.lean BadEdge.lean Young.lean YoungList.lean

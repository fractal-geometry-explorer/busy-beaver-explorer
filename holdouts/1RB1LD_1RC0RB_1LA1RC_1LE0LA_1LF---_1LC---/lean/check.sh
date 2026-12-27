#!/bin/bash
# Check this machine's Lean files with the shared library (tools/lean). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean Rules.lean Rebuild.lean Phase.lean FamBase.lean Carry.lean StepKit.lean Steps_start.lean Steps_0001h7.lean Walk.lean WalkComplete.lean Orbit.lean OrbitRun.lean Count.lean Far.lean

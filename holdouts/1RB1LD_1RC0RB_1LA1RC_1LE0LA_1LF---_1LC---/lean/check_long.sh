#!/bin/bash
# A long run of the map with compiled code (LongRun.lean, 5 minutes, 5 GB): no halt in the first 2^1700000000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Rebuild.lean Phase.lean FamBase.lean Carry.lean StepKit.lean Steps_start.lean Steps_0001h7.lean Walk.lean WalkComplete.lean Orbit.lean Count.lean Far.lean" LongRun.lean

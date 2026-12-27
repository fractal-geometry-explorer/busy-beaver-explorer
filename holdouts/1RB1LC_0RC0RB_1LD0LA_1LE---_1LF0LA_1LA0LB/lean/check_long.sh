#!/bin/bash
# A long run of the map with compiled code (LongRun.lean, 8 minutes, 2 GB): no halt in the first 2^1000000000 steps.
# Compiling the modules takes another 9 minutes the first time.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Rebuild.lean Phase.lean Family.lean FamilyRule.lean DeltaBound.lean StepPasses.lean StepRule.lean Glue.lean StepKit.lean Steps_1001h5.lean Steps_1001h7.lean Steps_11h7.lean Steps_1h5.lean Steps_001h7.lean Steps_0001h5.lean Steps_0001h7.lean Steps_start.lean WalkSteps.lean WalkMacro.lean WalkMapKit.lean WalkCorrKit.lean WalkCorr_1h5.lean WalkCorr_001h7.lean WalkCorr_1001h5.lean WalkCorr_1001h7.lean WalkCorr_11h7.lean WalkCorr_0001h5.lean WalkCorr_0001h7.lean WalkClosed.lean WalkCoverKit.lean WalkCover.lean WalkComplete.lean Orbit.lean Count.lean Far.lean" LongRun.lean

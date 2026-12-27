#!/bin/bash
# The proved round map run over the first 1,008 rounds (Bound.lean: no halt in the first 1.6*10^122 steps), with
# compiled code loaded for native_decide (tools/lean/check_native.sh).  About 2 minutes in all, the run itself
# 20 seconds (2 minutes without the compiled code).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Walls.lean Sweep.lean Never.lean Rounds.lean Jump.lean" Bound.lean

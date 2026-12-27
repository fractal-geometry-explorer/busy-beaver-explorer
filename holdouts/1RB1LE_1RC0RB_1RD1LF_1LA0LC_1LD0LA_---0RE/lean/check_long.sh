#!/bin/bash
# A long run of the map with compiled code (LongRun.lean, 12 minutes, 5 GB): no halt in the first 2^1000000000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Phase.lean Junction.lean JunctionPhase.lean Cross1.lean Cross2.lean Cross.lean CrossW.lean ReadWalk.lean RebuildComplete.lean Orbit.lean Count.lean Far.lean" LongRun.lean

#!/bin/bash
# 200 million rounds of the map, run with a queue, with compiled code (FarRun.lean): no halt in the first 2^1019000000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Shapes.lean Count.lean Bits.lean Junction.lean Overflow.lean Phase.lean Orbit.lean Invariant.lean Start.lean Family.lean Converse.lean LongRun.lean QueueRun.lean" FarRun.lean

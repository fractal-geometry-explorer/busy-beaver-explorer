#!/bin/bash
# 30 million overflows, run with a queue, with compiled code (FarRun.lean): no halt in the first 2^10723000000 steps. 17 minutes.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Shapes.lean Count.lean Bits.lean Overflow.lean Phase.lean Steps.lean Queue.lean QueueRun.lean" FarRun.lean

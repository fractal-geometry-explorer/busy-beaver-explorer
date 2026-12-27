#!/bin/bash
# 10,000 overflows of the orbit, with compiled code (Long.lean): no halt in the first 2^1037000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Shapes.lean Count.lean Bits.lean Overflow.lean Phase.lean Steps.lean" Long.lean

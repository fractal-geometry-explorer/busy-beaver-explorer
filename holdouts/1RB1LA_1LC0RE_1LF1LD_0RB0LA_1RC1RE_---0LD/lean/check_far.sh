#!/bin/bash
# A long run of the sequence with compiled code (FarLong.lean, about 8 minutes): no halt in the first 2^1000000000 - 4 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Macro.lean Collatz.lean Bound.lean Axioms.lean Preimage.lean Steps.lean Far.lean" FarLong.lean

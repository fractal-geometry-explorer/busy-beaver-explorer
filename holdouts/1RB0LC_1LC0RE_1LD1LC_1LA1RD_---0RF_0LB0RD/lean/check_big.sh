#!/bin/bash
# The memoized wave run (BoundFast.lean, no halt in the first 10^32 steps), with compiled code loaded for
# native_decide (tools/lean/check_native.sh).  About 6 minutes and 7 GB of memory.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Wave.lean Steps.lean Digits.lean Fast.lean" BoundFast.lean

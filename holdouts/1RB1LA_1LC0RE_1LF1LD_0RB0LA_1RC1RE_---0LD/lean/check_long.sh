#!/bin/bash
# A million terms of Doucette's sequence with compiled code (Long.lean, about 7 minutes): no halt in the first 2^938000 steps.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Macro.lean Collatz.lean Bound.lean Steps.lean" Long.lean

#!/bin/bash
# The long run of this machine: no halt in 10^360 steps (native_decide, about 100 seconds), on top of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean StackMap.lean Excursion.lean LongRun.lean LongBound.lean

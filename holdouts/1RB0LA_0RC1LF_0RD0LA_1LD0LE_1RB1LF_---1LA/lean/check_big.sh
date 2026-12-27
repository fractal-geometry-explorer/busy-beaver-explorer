#!/bin/bash
# The long run (RowFar.lean, no halt in 10^16 steps), with compiled code loaded for native_decide
# (tools/lean/check_native.sh).  About 6 minutes; not part of check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean ListRec.lean Signal.lean StepCount.lean RowRun.lean" RowFar.lean

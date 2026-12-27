#!/bin/bash
# No halt in the first 10^200,000 steps (LeapRun.lean, 10 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Model.lean Few.lean Leaps.lean" LeapRun.lean

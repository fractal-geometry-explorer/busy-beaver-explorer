#!/bin/bash
# No halt in the first 10^20,000,000 steps (WalkRun.lean, 32 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Leaves.lean Reset.lean ClosedMap.lean Walk.lean" WalkRun.lean

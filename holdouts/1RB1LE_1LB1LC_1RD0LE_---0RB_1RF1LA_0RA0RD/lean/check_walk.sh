#!/bin/bash
# No halt in the first 10^50,000,000 steps (WalkRun.lean, 14 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean DMRules.lean DMMap.lean Width.lean Walk.lean" WalkRun.lean

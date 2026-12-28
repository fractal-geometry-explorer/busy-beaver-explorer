#!/bin/bash
# No halt in the first 10^100,000,000 steps (WalkRun.lean, 3 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean VisitRules.lean Visit.lean Epochs.lean Walk.lean" WalkRun.lean

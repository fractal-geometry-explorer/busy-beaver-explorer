#!/bin/bash
# No halt in the first 10^10,000,000 steps (WalkRun.lean, 20 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean FoldRules.lean Fold.lean EventRules.lean Events.lean Far.lean Walk.lean" WalkRun.lean

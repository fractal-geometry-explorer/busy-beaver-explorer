#!/bin/bash
# No halt in the first 10^50,000,000 steps (WalkRun.lean, 19 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean CRule.lean MapThm.lean Chain.lean Early.lean Leap.lean Walk.lean" WalkRun.lean

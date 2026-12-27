#!/bin/bash
# No halt in the first 10^50,000,000 steps (JumpRun.lean, 13 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean DMRules.lean DMMap.lean Jump.lean" JumpRun.lean

#!/bin/bash
# 10^1000 steps from blank tape without a halt (JumpDeep.lean), with compiled code loaded for native_decide.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Jump.lean Blocks.lean" JumpDeep.lean

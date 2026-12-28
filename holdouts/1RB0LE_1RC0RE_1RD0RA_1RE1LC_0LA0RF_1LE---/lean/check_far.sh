#!/bin/bash
# The long bounded run (ParityFar.lean, 10^18 steps), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean ParityRun.lean" ParityFar.lean

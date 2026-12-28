#!/bin/bash
# No halt in the first 10^100,000,000 steps (FarRun.lean, 12 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Map.lean Far.lean" FarRun.lean

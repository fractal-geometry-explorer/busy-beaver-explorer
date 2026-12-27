#!/bin/bash
# No halt in the first 10^50,000,000 steps (FarRun.lean, 97 minutes), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Chain.lean Cases.lean Map.lean Orbit.lean Far.lean" FarRun.lean

#!/bin/bash
# No halt in the first 10^13,280,000 steps (FarRun.lean), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Phase.lean Round.lean Stack.lean RealRun.lean Far.lean" FarRun.lean

#!/bin/bash
# More than 10^100000 steps (Far.lean), with compiled code loaded for native_decide (tools/lean/check_native.sh):
# about 7 minutes and 3 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Seq.lean ModelBase.lean ModelRules.lean Model.lean CostRules.lean Fast.lean FastSound.lean" Far.lean

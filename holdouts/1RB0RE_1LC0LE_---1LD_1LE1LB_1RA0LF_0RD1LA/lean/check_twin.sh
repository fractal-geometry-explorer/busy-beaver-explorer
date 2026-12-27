#!/bin/bash
# The twin's long run (TwinLong.lean, 10^20000 steps), with compiled code loaded for native_decide (tools/lean/check_native.sh).
# Twin.lean itself needs no compiled code: the run is `drive` of Fast.lean.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check.sh . Machine.lean Blank.lean SymRun.lean Rebuild.lean Lists.lean Fast.lean Twin.lean > /dev/null
../../../tools/lean/check_native.sh . "Machine.lean SymRun.lean Rebuild.lean Lists.lean Fast.lean" TwinLong.lean

#!/bin/bash
# The long runs of the proved simulator (Fast.lean, FastRun.lean: 10^5000 steps for both machines with this table), with
# compiled code loaded for native_decide. About 6 minutes. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Game.lean Fast.lean" FastRun.lean

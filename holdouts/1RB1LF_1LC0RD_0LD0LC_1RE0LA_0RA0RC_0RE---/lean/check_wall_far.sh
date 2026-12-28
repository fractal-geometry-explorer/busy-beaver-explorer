#!/bin/bash
# The long bounded run (WallRunFar.lean, about 20 minutes), with compiled code loaded for native_decide.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean WallRun.lean" WallRunFar.lean

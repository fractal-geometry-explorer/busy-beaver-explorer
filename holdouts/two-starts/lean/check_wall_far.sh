#!/bin/bash
# The long bounded run (WallsAFar.lean, about 3 minutes), with compiled code loaded for native_decide.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "WallsA.lean TieRun.lean WallsACore.lean" WallsAFar.lean

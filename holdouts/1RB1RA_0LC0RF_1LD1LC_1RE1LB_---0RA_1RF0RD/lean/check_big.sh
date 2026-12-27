#!/bin/bash
# The long run of ClimbLong.lean (10^18 steps, about 15 minutes) with compiled code loaded for native_decide
# (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean ClimbDefs.lean" ClimbLong.lean

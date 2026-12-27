#!/bin/bash
# The long run of the walk (WalkLong.lean), with compiled code loaded for native_decide (tools/lean/check_native.sh).
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Blank.lean Rules.lean Round.lean Walk.lean" WalkLong.lean

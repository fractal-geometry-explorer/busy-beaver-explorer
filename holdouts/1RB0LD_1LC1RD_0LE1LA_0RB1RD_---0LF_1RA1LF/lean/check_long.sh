#!/bin/bash
# The long run (CarryLong.lean, native_decide) with compiled code loaded: tools/lean/check_native.sh.  About 5 minutes, 4 GB.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean Macro.lean Reduce.lean MacroRun.lean SameOrbit.lean CarryLink.lean" CarryLong.lean

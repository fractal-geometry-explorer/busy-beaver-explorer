#!/bin/bash
# The long run (EraFar.lean), with compiled code loaded: ten minutes on 4 cores. LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
../../../tools/lean/check_native.sh . "Machine.lean EraRun.lean EraClasses.lean" EraFar.lean
echo "LONG RUN CHECKED"

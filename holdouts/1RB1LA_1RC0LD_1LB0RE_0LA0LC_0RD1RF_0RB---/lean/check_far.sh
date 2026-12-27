#!/bin/bash
# Check the long runs GroupFarA.lean, GroupFarB.lean and GroupFarC.lean side by side with compiled code (about 5
# minutes on 3 cores). LEAN, LEANLIB as for tools/lean/check.sh.
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
export LEAN LEANLIB
../../../tools/lean/check_native.sh . "Machine.lean Many.lean Rules.lean ManyRules.lean GroupRun.lean GroupSound.lean" > /dev/null
../../../tools/lean/check.sh . Machine.lean Many.lean Rules.lean ManyRules.lean GroupRun.lean GroupSound.lean GroupBounds.lean
export LEAN_PATH="$LEANLIB:../../../tools/lean/out:out"
pids=
for k in A B C; do "$LEAN" --load-dynlib=out/native/lib.so GroupFar$k.lean & pids="$pids $!"; done
for p in $pids; do wait "$p"; done
echo "LONG RUNS CHECKED"

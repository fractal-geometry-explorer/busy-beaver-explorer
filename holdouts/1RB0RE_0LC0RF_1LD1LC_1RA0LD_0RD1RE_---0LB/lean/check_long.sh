#!/bin/bash
# The three long runs (Long.lean, LongMirror.lean, LongPartner.lean; about a minute each, two at a time), with compiled code loaded.
# The other files are checked by check.sh.
cd "$(dirname "$0")"
mkdir -p out
../../../tools/lean/check_native.sh . "Machine.lean Ends.lean Sweeps.lean Levels.lean Partners.lean" > out/native.log 2>&1 || { cat out/native.log; exit 1; }
export LEAN=${LEAN:-lean}
export LEAN_PATH="${LEANLIB:-$(dirname "$(command -v "$LEAN")")/../lib/lean}:../../../tools/lean/out:out"
printf '%s\n' Long.lean LongMirror.lean LongPartner.lean | xargs -P 2 -I {} "$LEAN" --load-dynlib=out/native/lib.so {} || exit 1
echo "ALL CHECKED"

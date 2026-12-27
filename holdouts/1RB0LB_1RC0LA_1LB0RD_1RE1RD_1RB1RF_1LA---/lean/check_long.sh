#!/bin/bash
# Check the long runs (LongBound.lean) with compiled code. LEAN, LEANLIB as for tools/lean/check.sh.
#
#   check_long.sh                       the proofs
#   check_long.sh find A|B LOG2 FILE    search again for the rules of start A or B, up to 2^LOG2 steps, and write them to FILE
set -e
cd "$(dirname "$0")"
MODS="Machine.lean GapPass.lean FastPass.lean Starts.lean"
if [ "$1" = find ]; then
  FILE="$(realpath "$4")"
  ../../../tools/lean/check_native.sh . "$MODS" > /dev/null
  LEANLIB=${LEANLIB:-"$(dirname "$(command -v "${LEAN:-lean}")")/../lib/lean"}
  export LEAN_PATH="$LEANLIB:../../../tools/lean/out:out"
  exec "${LEAN:-lean}" --load-dynlib=out/native/lib.so --run FindRules.lean "$2" "$3" "$FILE"
fi
../../../tools/lean/check_native.sh . "$MODS" LongBound.lean

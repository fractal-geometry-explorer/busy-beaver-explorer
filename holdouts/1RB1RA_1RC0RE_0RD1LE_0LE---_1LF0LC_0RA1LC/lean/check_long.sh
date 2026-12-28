#!/bin/bash
# Check the run of 10^100 steps (LongFronts.lean) with compiled code (some minutes). LEAN, LEANLIB as for tools/lean/check.sh.
# The other files are checked by check.sh.
#
#   check_long.sh                  the proof
#   check_long.sh meetings K       no proof: where fronts meet up to 2^K trips (Meetings.lean; K = 160 takes a minute)
set -e
cd "$(dirname "$0")"
MODS="Machine.lean Words.lean Fronts.lean"
if [ "$1" = meetings ]; then
  ../../../tools/lean/check_native.sh . "$MODS Meetings.lean" > /dev/null
  LEANLIB=${LEANLIB:-"$(dirname "$(command -v "${LEAN:-lean}")")/../lib/lean"}
  export LEAN_PATH="$LEANLIB:../../../tools/lean/out:out"
  exec "${LEAN:-lean}" --load-dynlib=out/native/lib.so --run Meetings.lean "$2"
fi
../../../tools/lean/check_native.sh . "$MODS" LongFronts.lean

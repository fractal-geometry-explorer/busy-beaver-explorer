#!/bin/bash
# The run of 10^13 steps with compiled code loaded: ten parts of about 20 minutes each, JOBS (default 3) at a time, then Run13.lean, which joins them.
# A part whose .olean is newer than the compiled code is kept, so a run that was stopped goes on.  The other files are checked by check.sh.
#   usage: check_long.sh [PART...]   (default: 1 to 10 and Run13)
set -e
cd "$(dirname "$0")"
export LEAN="$(readlink -f "$(command -v "${LEAN:-lean}")")"
MODULES="Machine.lean Long.lean"
if [ ! -f out/native/lib.so ] || [ -n "$(find $MODULES ../../../tools/lean/TM/BlockTable.lean -newer out/native/lib.so)" ]; then
  ../../../tools/lean/check_native.sh . "$MODULES" > /dev/null
fi
export LEAN_PATH="${LEANLIB:-$(dirname "$LEAN")/../lib/lean}:../../../tools/lean/out:out"
part() {
  local new=1 f
  for f in out/native/lib.so "Part$1.lean" "Place$1.lean" "Place$(($1 - 1)).lean"; do
    if [ -f "$f" ] && ! [ "out/Part$1.olean" -nt "$f" ]; then new=; fi
  done
  [ -n "$new" ] && return 0
  "$LEAN" --load-dynlib=out/native/lib.so -o "out/Part$1.tmp" "Part$1.lean"
  mv "out/Part$1.tmp" "out/Part$1.olean"; echo "part $1 checked"
}
export -f part
[ $# = 0 ] && { set -- 1 2 3 4 5 6 7 8 9 10; ALL=1; }
for i in "$@"; do for j in $((i - 1)) $i; do [ $j = 0 ] || "$LEAN" "Place$j.lean" -o "out/Place$j.olean"; done; done
printf '%s\n' "$@" | xargs -P "${JOBS:-3}" -I {} bash -ec 'part {}'
if [ -n "$ALL" ]; then "$LEAN" Run13.lean; echo "ALL CHECKED"; fi

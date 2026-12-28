#!/bin/bash
# Build the compiled sweep program of the run in blocks (WaysSweep.lean) and run it on machines.
# usage: LEAN=... LEANLIB=... tools/lean/sweep/ways_sweep.sh MILLISECONDS K1,K2,... MACHINE...
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
LIB="$(cd "$HERE/.." && pwd)"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
LEANC="$(dirname "$(command -v "$LEAN")")/leanc"
B="$HERE/out/ways"
if [ ! -x "$B/ways_sweep" ]; then
  "$LIB/check.sh" > /dev/null
  mkdir -p "$B"
  export LEAN_PATH="$LEANLIB:$LIB/out"
  (cd "$LIB" && $LEAN TM/Ways.lean -c "$B/TM_Ways.c")
  (cd "$HERE" && $LEAN WaysSweep.lean -c "$B/WaysSweep.c")
  for f in "$B"/*.c; do "$LEANC" -c -O3 "$f" -o "${f%.c}.o"; done
  "$LEANC" -o "$B/ways_sweep" "$B"/*.o
fi
"$B/ways_sweep" "$@"

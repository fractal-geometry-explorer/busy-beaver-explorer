#!/bin/bash
# Build the compiled sweep program of the checked accelerated simulator (RSimSweep.lean) and run it on machines.
# usage: [EVERY=30] LEAN=... LEANLIB=... tools/lean/sweep/rsim_sweep.sh SECONDS MACHINE...   (one line per machine;
# with EVERY, also the depth reached every EVERY seconds)
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
LIB="$(cd "$HERE/.." && pwd)"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
LEANC="$(dirname "$(command -v "$LEAN")")/leanc"
SECS="$1"; shift
B="$HERE/out"
if [ ! -x "$B/rsim_sweep" ]; then
  "$LIB/check.sh" > /dev/null
  mkdir -p "$B"
  export LEAN_PATH="$LEANLIB:$LIB/out"
  for f in Basic Fin CTL ListFrame Sync Insert Resync Rounds RLE RSim; do (cd "$LIB" && $LEAN TM/$f.lean -c "$B/TM_$f.c"); done
  (cd "$HERE" && $LEAN RSimSweep.lean -c "$B/RSimSweep.c")
  for f in "$B"/*.c; do "$LEANC" -c -O3 "$f" -o "${f%.c}.o"; done
  "$LEANC" -o "$B/rsim_sweep" "$B"/*.o
fi
for m in "$@"; do "$B/rsim_sweep" "$m" "$SECS" $EVERY; done

#!/bin/bash
# Build rsim_dump (needs Lean 4.34.0: LEAN=/path/to/lean, or lean on the PATH)
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
LIB="$(cd "$HERE/../../../tools/lean" && pwd)"
LEAN=${LEAN:-lean}
if [ -z "$LEANLIB" ]; then LEANLIB="$(dirname "$(command -v "$LEAN")")/../lib/lean"; fi
LEANC="$(dirname "$(command -v "$LEAN")")/leanc"
B="$HERE/out"
"$LIB/check.sh" > /dev/null
mkdir -p "$B"
export LEAN_PATH="$LEANLIB:$LIB/out"
for f in Basic Fin CTL ListFrame Sync Insert Resync Rounds RLE RSim; do (cd "$LIB" && $LEAN TM/$f.lean -c "$B/TM_$f.c"); done
mkdir -p "$B/olean"
(cd "$HERE" && LEAN_PATH="$LEAN_PATH:$B/olean" $LEAN RSimExact.lean -o "$B/olean/RSimExact.olean" -c "$B/RSimExact.c")
(cd "$HERE" && LEAN_PATH="$LEAN_PATH:$B/olean" $LEAN RSimDump.lean -c "$B/RSimDump.c")
for f in "$B"/*.c; do "$LEANC" -c -O3 "$f" -o "${f%.c}.o"; done
"$LEANC" -o "$B/rsim_dump" "$B"/*.o
echo built "$B/rsim_dump"

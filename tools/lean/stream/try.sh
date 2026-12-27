#!/bin/bash
# How far does the stream program (tools/lean/TM/Stream.lean) get on a machine?  Compiles it and runs it with the targets 2^T, 2^(2T), ...
#   tools/lean/stream/try.sh MACHINE W K T [once]     W: cells in a block, K: crossings a guess looks back, e.g. 6 6 100
# Good settings differ from machine to machine; W from 2 to 12 and K from 4 to 12 are worth a try. Stop it with Ctrl-C.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"; L="$HERE/.."; O="${TMPDIR:-/tmp}/tm-stream"
if [ ! -x "$O/run" ] || [ "$L/TM/Stream.lean" -nt "$O/run" ]; then
  mkdir -p "$O/TM"; export LEAN_PATH="$O"
  for f in Basic Insert Stream; do (cd "$L" && lean "TM/$f.lean" -o "$O/TM/$f.olean" -c "$O/$f.c" > /dev/null); done
  (cd "$HERE" && lean Main.lean -c "$O/Main.c")
  C="$(lean --print-prefix)/bin/leanc"
  for f in Basic Insert Stream Main; do "$C" -c -O3 "$O/$f.c" -o "$O/$f.o"; done
  "$C" -o "$O/run" "$O"/{Basic,Insert,Stream,Main}.o
fi
ulimit -s unlimited || true
if [ -n "$5" ]; then exec "$O/run" "$1" "$2" "$3" "$4"; else exec "$O/run" "$1" "$2" "$3" "$4" more; fi

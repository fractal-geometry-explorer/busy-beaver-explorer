#!/bin/bash
# Which of many tapes halt?  Runs the program of tools/lean/TM/Stream.lean from every tape on standard input.
#   tools/lean/stream/many.sh MACHINE W K T TURNS < tapes
# A tape is a line of 0s and 1s; the head starts on its first cell in state A, or, with a letter in the line (0110C101, as
# tools/c/damage.c writes them), on the cell after the letter in that state. All other cells are blank. W, K as in try.sh. Each
# tape is followed for 2^T steps or TURNS turns of the program (6000 is plenty when W and K suit the machine).
# Answers: HALT 2^s (s: binary logarithm of a step at most one crossing before the halt), alive (2^T steps without a halt), undecided.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"; L="$HERE/.."; O="${TMPDIR:-/tmp}/tm-stream-many"
if [ ! -x "$O/many" ] || [ "$L/TM/Stream.lean" -nt "$O/many" ] || [ "$HERE/Many.lean" -nt "$O/many" ]; then
  mkdir -p "$O/TM"; export LEAN_PATH="$O"
  for f in Basic Insert Stream; do (cd "$L" && lean "TM/$f.lean" -o "$O/TM/$f.olean" -c "$O/$f.c" > /dev/null); done
  (cd "$HERE" && lean Many.lean -c "$O/Many.c")
  C="$(lean --print-prefix)/bin/leanc"
  for f in Basic Insert Stream Many; do "$C" -c -O3 "$O/$f.c" -o "$O/$f.o"; done
  "$C" -o "$O/many" "$O"/{Basic,Insert,Stream,Many}.o
fi
ulimit -s unlimited || true
exec "$O/many" "$1" "$2" "$3" "$4" "$5"

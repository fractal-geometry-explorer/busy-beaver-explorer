#!/bin/bash
# Check RoundsFar.lean (43 rounds, no halt in 10^144000 steps): about four minutes and 2.5 GB. Run check.sh first.
set -e
cd "$(dirname "$0")"
HERE=../../../tools/lean
LEAN="${LEAN:-lean}"
LEANLIB="${LEANLIB:-$(dirname "$(readlink -f "$(command -v "$LEAN")")")/../lib/lean}"
export LEAN_PATH="$LEANLIB:$HERE/out:out"
"$LEAN" --load-dynlib=out/native/lib.so -o out/Rounds.olean Rounds.lean
"$LEAN" --load-dynlib=out/native/lib.so RoundsFar.lean
echo "ALL CHECKED"

#!/bin/bash
# The long run (Leg1.lean ..., Long.lean): 7 to 18 minutes a leg with compiled code loaded, JOBS (default 2) legs at a time.
# The other files are checked by check.sh.   usage: check_long.sh [FIRST LAST]   (without arguments: all legs, then Long.lean)
set -e
cd "$(dirname "$0")"
mkdir -p out
N=$(ls Leg*Data.lean | wc -l)
export LEAN="$(readlink -f "$(command -v "${LEAN:-lean}")")"
../../../tools/lean/check_native.sh . "Machine.lean Rules.lean Replay.lean $(seq -f 'Leg%gData.lean' 1 "$N" | tr '\n' ' ')" > out/native.log 2>&1
export LEAN_PATH="${LEANLIB:-$(dirname "$LEAN")/../lib/lean}:../../../tools/lean/out:out"
seq "${1:-1}" "${2:-$N}" | xargs -P "${JOBS:-2}" -I {} "$LEAN" --load-dynlib=out/native/lib.so -o out/Leg{}.olean Leg{}.lean
[ -n "$1" ] && exit 0
"$LEAN" Long.lean
echo "ALL CHECKED"

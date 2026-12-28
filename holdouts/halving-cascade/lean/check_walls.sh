#!/bin/bash
# The long runs wall by wall (Walls1.lean to Walls9.lean, 13 to 85 minutes each, four at a time), with compiled code loaded.
# The other files are checked by check.sh.  usage: check_walls.sh [first [last]]
set -e
cd "$(dirname "$0")"
mkdir -p out
../../../tools/lean/check_native.sh . "Core.lean Nine.lean Letters.lean FarEnd.lean Row.lean Play.lean WallNine.lean Detour.lean" > out/native.log 2>&1
export LEAN=${LEAN:-lean}
export LEAN_PATH="${LEANLIB:-$(dirname "$(command -v "$LEAN")")/../lib/lean}:../../../tools/lean/out:out"
seq ${1:-1} ${2:-9} | xargs -P 4 -I {} "$LEAN" --load-dynlib=out/native/lib.so Walls{}.lean
echo "ALL CHECKED"

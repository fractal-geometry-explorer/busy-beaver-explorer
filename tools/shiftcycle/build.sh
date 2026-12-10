#!/bin/bash
# Build `cyc`, the compiled shifted-cycle search of tools/lean/TM/RSimCycle.lean, for any 6-state machine:
#   tools/shiftcycle/build.sh && /tmp/shiftcycle/cyc <TNF machine> <fuel>
# It prints whether a checked shifted cycle was found (a hit is then proved in Lean by `cycle_ok` with native_decide).
set -e
. /etc/profile.d/lean.sh
HERE="$(cd "$(dirname "$0")" && pwd)"; B="$HERE/../lean"; O=/tmp/shiftcycle
"$B/check.sh" > /dev/null
mkdir -p $O/c; export LEAN_PATH=$LEANLIB:$B/out
(cd "$HERE" && $LEAN CycMain.lean -c $O/CycMain.c)
for f in Basic RLE RSim RSimCycle; do (cd "$B" && $LEAN TM/$f.lean -c $O/c/TM_$f.c 2>/dev/null); done
"$(dirname $LEAN)/leanc" -O3 $O/CycMain.c $O/c/*.c -o $O/cyc
echo "built $O/cyc"

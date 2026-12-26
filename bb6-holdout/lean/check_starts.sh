#!/bin/bash
# Check BB6/Starts.lean and thm/OtherStarts.lean (two more machines on this table) and only what they need: about a minute.
# usage: LEAN=/path/to/lean LEANLIB=/path/to/lib/lean ./check_starts.sh
set -e
cd "$(dirname "$0")"
LEAN=${LEAN:-lean}
LEANLIB=${LEANLIB:-$($LEAN --print-prefix)/lib/lean}
export LEANLIB
LEAN=$LEAN ./check.sh
export LEAN_PATH="$LEANLIB:$PWD/out"
for f in RouteTree CleanTree RouteExplore Count3 Starts; do
  echo "== BB6/$f.lean"; $LEAN BB6/$f.lean -o out/BB6/$f.olean
done
for f in PrefixBase CleanTheorem OtherStarts; do
  echo "== thm/$f.lean"; $LEAN thm/$f.lean -o out/$f.olean
done
echo "STARTS CHECKED"

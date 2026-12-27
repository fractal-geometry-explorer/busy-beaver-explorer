#!/bin/bash
# Find the closed set of the wall proof again (about 5 minutes, 4 cores) and write it to WORK/WallData.lean.
# usage: cert/run.sh [WORK]
# The test words are drawn at random, so another run can end with another closed set; Lean checks whichever is used.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
WORK=${1:-$(mktemp -d)}
mkdir -p "$WORK/tb"
for f in pool pt back tb6 emit; do g++ -O2 -std=c++17 -o "$WORK/$f" "$HERE/$f.cpp"; done
cd "$WORK"
# test words: words that use up two or more blocks of the wall, then for each word how soon it is back at each level
for i in 1 2 3; do ./pool $i 40 | awk 'length($2) < 80' > pool$i & done; wait
cat pool1 pool2 pool3 > poolx
for i in 0 1 2 3; do ./pt $i -12 14 5000 > pt$i & done; wait
cat pt0 pt1 pt2 pt3 > ptall
# the words that are back at the top within 3 crossings, exactly
./back 14 9 3
# crossing by crossing from the top, simplifying the sets that grow over 10,000 states
SEED=3 T0=22 POOL=ptall ./tb6 5 4 60 e 30000 10000
./emit e 3 10
python3 "$HERE/gen.py" D_e > WallData.lean
python3 "$HERE/start.py" D_e A
python3 "$HERE/start.py" D_e F
echo "written: $WORK/WallData.lean"

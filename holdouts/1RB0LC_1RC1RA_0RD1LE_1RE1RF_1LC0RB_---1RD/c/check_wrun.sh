#!/bin/sh
# check_wrun.sh : the word-run simulator against direct simulation, step count at every 1000th record to 3e9 steps
set -e
D=$(cd "$(dirname "$0")" && pwd); M=1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD; W=$(mktemp -d)
gcc -O2 -o "$W/records" "$D/records.c"; g++ -O2 -o "$W/wrun" "$D/wrun.cpp"
"$W/records" $M 3000000000 1000 > "$W/a.txt"
N=$(tail -1 "$W/a.txt" | cut -d' ' -f1)
"$W/wrun" $M $N --every 1000 2>/dev/null | cut -d' ' -f1,2 > "$W/b.txt"
cmp "$W/a.txt" "$W/b.txt" && echo "wrun agrees with direct simulation at $(wc -l < "$W/a.txt") records up to step $(tail -1 "$W/a.txt" | cut -d' ' -f2)"
rm -r "$W"

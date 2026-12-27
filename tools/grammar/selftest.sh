#!/bin/sh
# selftest.sh : builds the tools, then checks on three machines that the grammar regenerates the turn sequence exactly
set -e
D=$(cd "$(dirname "$0")" && pwd); W=$(mktemp -d)
gcc -O2 -o "$D/turnseq" "$D/turnseq.c"; g++ -O2 -o "$D/repair" "$D/repair.cpp"; g++ -O2 -o "$D/repair2" "$D/repair2.cpp"
for M in 1RB0LF_1RC1RB_1LD0RA_1LA0LE_0LC1LC_1LE--- 1RB0RA_1LC0RA_0LD0LC_1RD1RE_1LF0LE_---0LB 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF; do
  "$D/turnseq" $M 100000000 2000000 "$W/t.bin" > /dev/null
  "$D/repair2" "$W/t.bin" "$W/s.json" > /dev/null
  python3 "$D/levels.py" "$W/s.json" --verify "$W/t.bin"
done
rm -r "$W"; echo "grammar selftest passed"

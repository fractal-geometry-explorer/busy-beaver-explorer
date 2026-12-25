#!/bin/sh
# Compares runjump with a plain run on three machines and with the known halt of the 5-state champion. About half a minute.
set -e
here=$(cd "$(dirname "$0")" && pwd); d=$(mktemp -d); trap 'rm -rf "$d"' EXIT
g++ -O2 -std=c++17 -o "$d/runjump" "$here/runjump.cpp" -lgmpxx -lgmp; g++ -O2 -o "$d/plaincheck" "$here/plaincheck.cpp"
T=1RB1LD_0RC1LE_1RD0LA_1RE0RF_1LF0LC_---1LB
EV=1 "$d/runjump" $T 60 2 60000 | "$d/plaincheck" $T 1e9
EV=1 "$d/runjump" 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC 60 2 60000 | "$d/plaincheck" 1RB1RF_1RC0RB_0RD1LF_1LE1RE_1LA---_1RA0LC 1e9
EV=99999999 "$d/runjump" $T 60 2 200000 | "$d/plaincheck" $T 3e9   # only the tapes right after jumps
B=1RB1LC_1RC1RB_1RD0LE_1LA1LD_---0LA_------
EV=99999999 "$d/runjump" $B 60 2 60000 | "$d/plaincheck" $B 1e8
"$d/runjump" $B 60 | grep -A1 HALT

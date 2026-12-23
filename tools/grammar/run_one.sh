#!/bin/sh
# run_one.sh MACHINE OUTDIR [MAXSTEPS] [MAXTURNS] : turn sequence, grammar at three prefix sizes, hierarchy read-out, tolerant folding
set -e
D=$(dirname "$0"); M=$1; O=$2/$M; S=${3:-1000000000}; T=${4:-100000000}; mkdir -p "$O"; W=$(mktemp -d)
"$D/turnseq" "$M" "$S" "$T" "$W/t.bin" > "$O/run.txt"
N=$(cut -d' ' -f2 "$O/run.txt")
: > "$O/scaling.txt"
for k in 16 4; do "$D/repair2" "$W/t.bin" /dev/null $((N/k)) >> "$O/scaling.txt"; done
"$D/repair" "$W/t.bin" /dev/null > "$O/exact.txt"
"$D/repair2" "$W/t.bin" "$W/s.json" >> "$O/scaling.txt"
rm "$W/t.bin"
python3 "$D/levels.py" "$W/s.json" --show 4 --width 4000 > "$O/levels.txt"
python3 "$D/coarse.py" "$W/s.json" --show 6 --phases "$O/phases.json" > "$O/coarse.txt"
rm -r "$W"

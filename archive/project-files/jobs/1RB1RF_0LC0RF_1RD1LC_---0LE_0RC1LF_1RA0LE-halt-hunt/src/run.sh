#!/bin/sh
# longrun driver: the blank-tape orbit of the rule map of 1RB1RF_0LC0RF_1RD1LC_---0LE_0RC1LF_1RA0LE, from 2e13 rules
# (state of c/rounds_run2.txt) to TARGET rules, 30 rules per table step (tentfast.c, K = 10, NOSTEPS hunt build).

TARGET=${TARGET:-200000000000000}
CK=${CK:-100000000000}
SRC=$(pwd)
cd "$LR_CKPT"
if [ ! -f state.txt ]; then
  echo "21791717891646 3083227178433 20000000000000 0 2 0 8 0 2 0 4 0 2 0 3 0 2 0 4 0 0 0 7 0 2 0 5 0 5 0 1 0 5 0 6 0 2" > state.txt.tmp
  mv state.txt.tmp state.txt
fi
R0=$(cut -d' ' -f3 state.txt)
# a new output file per resume point (overwritten if the same point is resumed again)
"$SRC/tf" "$SRC/tab10.bin" "$TARGET" "$CK" state.txt > "out-$R0.txt.part" 2>&1 &
P=$!
trap 'kill $P 2>/dev/null; wait $P; mv "out-$R0.txt.part" "out-$R0.txt"; exit 143' TERM
# PROGRESS line every ~minute
while kill -0 $P 2>/dev/null; do
  sleep 60
  set -- $(cat state.txt); echo "rules $3 B($1, $2) hits d=0: ${21}" > PROGRESS.tmp && mv PROGRESS.tmp PROGRESS
done
wait $P; rc=$?
mv "out-$R0.txt.part" "out-$R0.txt"
set -- $(cat state.txt); echo "rules $3 B($1, $2) hits d=0: ${21}" > PROGRESS.tmp && mv PROGRESS.tmp PROGRESS
if [ -f HALT.txt ]; then echo "HALT found"; cat HALT.txt; exit 0; fi
[ $rc -eq 0 ] && grep -q "^end rules $TARGET " "out-$R0.txt" && exit 0
exit 2

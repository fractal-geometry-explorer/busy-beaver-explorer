#!/bin/bash
# longrun program: the fixed block accelerator (bacc.cpp) for 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC.
# State in $LR_CKPT: ck6.txt (bacc checkpoint, written by bacc itself via tmp+rename every 5e9 steps),
# summ.txt (block summaries every 1e10 steps, replaced as a whole), keepb (last 2e11 bucket published).
# Checked every 15 s: every time the step count passes a new multiple of 2e11 the checkpoint is copied, write-once, to $KEEP
# so that the plain-check jobs can simulate the stretch between two kept checkpoints.
M=1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC
KEEP=/mnt/project-files/lead16-0RE1LC/keep
C=$LR_CKPT
mkdir -p $KEEP
[ -s $C/ck6.txt ] || { echo "no checkpoint in $C"; exit 3; }
cp $C/ck6.txt ck_resume.txt; S=$(sed -n 3p ck_resume.txt)
if [ -s $C/summ.txt ]; then cp $C/summ.txt summ.local; else : > summ.local; fi
./bacc $M -from ck_resume.txt $S -to 8e13 -every 1e10 -ckpt $C/ck6.txt 5e9 >> summ.local 2>> err.local &
P=$!
publish() {
  cp summ.local $C/summ.txt.tmp && mv $C/summ.txt.tmp $C/summ.txt
  [ -s $C/ck6.txt ] || return
  s=$(sed -n 3p $C/ck6.txt); b=$((s/2000000000000)); kb=$(cat $C/keepb2 2>/dev/null || echo -1)
  if [ "$b" -gt "$kb" ] && [ ! -e $KEEP/ck_$s.txt ]; then
    cp $C/ck6.txt ck_copy.txt && [ "$(sed -n 3p ck_copy.txt)" = "$s" ] && cp ck_copy.txt $KEEP/ck_$s.txt.part && mv $KEEP/ck_$s.txt.part $KEEP/ck_$s.txt && { echo $b > $C/keepb2.tmp; mv $C/keepb2.tmp $C/keepb2; }
  fi
  echo "step $s state $(head -1 $C/ck6.txt | cut -d' ' -f3) $(tail -1 summ.local | sed 's/.*:://' | cut -c1-120)" > $C/PROGRESS.tmp && mv $C/PROGRESS.tmp $C/PROGRESS
}
trap 'kill $P 2>/dev/null; wait $P; publish; exit 143' TERM
while kill -0 $P 2>/dev/null; do sleep 15 & wait $!; publish; done
wait $P; rc=$?
publish
grep -q HALT summ.local && cp summ.local $C/HALT-summary.txt
exit $rc

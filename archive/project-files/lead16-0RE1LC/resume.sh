#!/bin/sh
# resume the 0RE1LC accelerated run from the newest checkpoint (ck5.txt, else ck_2140.txt)
cd /tmp/claude-0/s/acc
pgrep -x bacc5 >/dev/null && { echo already running; exit 0; }
if [ -s ck5.txt ]; then cp ck5.txt ck_resume.txt; S=$(sed -n 3p ck_resume.txt); else cp ck_2140.txt ck_resume.txt; S=2140000000000; fi
echo "resume from $S" >> resume.log
setsid nohup ./bacc5 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC -from ck_resume.txt $S -to 1e15 -every 1e9 -ckpt ck5.txt 5e9 -dump end5.txt >> run5.txt 2>&1 < /dev/null &
echo started from $S

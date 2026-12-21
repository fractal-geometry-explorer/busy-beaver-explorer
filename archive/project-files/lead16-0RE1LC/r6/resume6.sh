#!/bin/sh
# fixed accelerator (bfix), re-run from the plain tape at 5e11; resumes from ck6.txt
cd /tmp/claude-0/s/r6
pgrep -x bfix >/dev/null && { echo already running; exit 0; }
if [ -s ck6.txt ]; then cp ck6.txt ck_resume.txt; F=ck_resume.txt; S=$(sed -n 3p ck_resume.txt); else F=/tmp/claude-0/s/snaps2/500000000000.txt; S=500000000000; fi
echo "resume from $S $(date -u +%FT%TZ)" >> resume.log
setsid nohup ./bfix 1RB1RE_1RC0RF_0LD---_1LE1LD_1RA0LB_0RE1LC -from $F $S -to 1e15 -every 1e9 -ckpt ck6.txt 5e9 >> run6.txt 2>> err6.txt < /dev/null &
echo started from $S

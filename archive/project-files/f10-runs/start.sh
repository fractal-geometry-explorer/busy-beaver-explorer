#!/bin/sh
# restart all long runs after a container restart (safe to call again)
cd /mnt/project-files/f10-runs/
mkdir -p /home/user/s15414 /home/user/accel
gcc -O2 -w -o /home/user/s15414/series s15414/series.c
g++ -O2 -w -o /home/user/accel/rleaccel rleaccel.cpp
pgrep -f "s15414/series" >/dev/null || (cd s15414 && nohup /home/user/s15414/series 1000000000000000000 run.ck >> run.log 2>&1 &)
M=1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB
pgrep -f "rleaccel $M" >/dev/null || nohup /home/user/accel/rleaccel $M 2 1000000000000000000 long-$M.ck 900 >> long-$M.log 2>&1 &
pgrep -f "queue.sh 0" >/dev/null || nohup sh queue.sh 0 > /dev/null 2>&1 &
pgrep -f "queue.sh 1" >/dev/null || nohup sh queue.sh 1 > /dev/null 2>&1 &

#!/bin/sh
# restart everything after a container restart
cd /tmp/claude-0/s/r6
./resume6.sh >/dev/null; ./keep.sh
for w in 0 1 2; do pgrep -f "verify.sh $w 3" >/dev/null || setsid nohup ./verify.sh $w 3 > /dev/null 2>&1 < /dev/null & done
cp ck6.txt /mnt/project-files/lead16-0RE1LC/r6/ck6-latest.txt 2>/dev/null

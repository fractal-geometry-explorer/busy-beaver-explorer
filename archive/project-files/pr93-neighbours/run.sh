#!/bin/sh
# usage: run.sh START LIMIT  -- chunk of rs2 (resumes from checkpoints), output appended per chunk in a new file
cd /home/user/eng || exit 1
T=$(date +%s)
./rs3 $1 $2 /mnt/project-files/pr93-neighbours/ck > /home/user/eng/out_$1_$T.txt 2>&1 &
P=$!
while kill -0 $P 2>/dev/null; do sleep 300; cp /home/user/eng/out_$1_$T.txt /mnt/project-files/pr93-neighbours/out_$1_$T.txt; done
cp /home/user/eng/out_$1_$T.txt /mnt/project-files/pr93-neighbours/out_$1_$T.txt

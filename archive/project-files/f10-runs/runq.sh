#!/bin/sh
# run the whole queue with 4 workers in the foreground (for a tracked background task)
cd /mnt/project-files/f10-runs/
g++ -O2 -w -o /home/user/accel/rleaccel rleaccel.cpp
for p in 0 1 2 3; do sh queue.sh $p 4 & done
wait
ls q | grep -c done

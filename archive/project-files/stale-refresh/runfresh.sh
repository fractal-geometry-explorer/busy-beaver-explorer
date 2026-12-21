#!/bin/bash
# usage: runfresh.sh LIST SECONDS ; runs rleaccel_rec auto on each machine, 4 at a time, output in fresh/<M>.txt
cd /home/user/busy-beaver-explorer/tools/py
cat "$1" | xargs -P 4 -I{} sh -c 'timeout $(( '"$2"' + 120 )) python3 bbtools/rleaccel_rec.py {} auto '"$2"' > /tmp/fresh_{}.txt 2>&1; cp /tmp/fresh_{}.txt /mnt/project-files/stale-refresh/fresh/{}.txt'

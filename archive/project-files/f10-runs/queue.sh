#!/bin/sh
# 30-minute compiled runs of every machine in queue.txt (machine K); resumable: finished machines have q/<m>.done
# usage: sh queue.sh PART [NPARTS]
cd /mnt/project-files/f10-runs/ && mkdir -p q
B=/home/user/accel/rleaccel
part=$1; np=${2:-2}
n=0
while read m k; do
  n=$((n+1)); [ $((n % np)) -eq $part ] || continue
  [ -f q/$m.done ] && continue
  timeout 1800 $B $m $k 1000000000000000 q/$m.ck 300 >> q/$m.log 2>&1
  rc=$?
  if [ $rc -eq 124 ] || [ $rc -eq 0 ]; then touch q/$m.done; else exit 1; fi
done < queue.txt

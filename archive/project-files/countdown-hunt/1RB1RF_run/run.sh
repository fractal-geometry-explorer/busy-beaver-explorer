#!/bin/bash
mkdir -p /home/user/cdrun
D=/mnt/project-files/countdown-hunt/1RB1RF_run
cd /home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---/py
while true; do
  python3 cycle.py run 16952800000 300000 $D/ckpt.pkl $D/ckpt.pkl >> /home/user/cdrun/run.log 2>&1
  cp /home/user/cdrun/run.log $D/run.log
  grep -q "^stopped:" /home/user/cdrun/run.log && break
  sleep 30
done

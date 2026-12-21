#!/bin/bash
# workers 3-4: Python engine rounds over py_maps.txt, budget per map per round doubling from 900 s
cd /home/user/busy-beaver-explorer/tools/sweep
for T in 900 1800 3600 7200 14400; do
  cat /mnt/project-files/map-sweep/py_maps.txt | xargs -P2 -I{} sh -c "python3 engine.py run {} --seconds $T --ckpt /mnt/project-files/map-sweep/ckpt --every 300 >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/{}.log 2>&1"
  echo "round $T done $(date)" >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/rounds.log
done

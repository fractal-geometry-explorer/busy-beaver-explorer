#!/bin/bash
# worker 1: small-number C maps, 1e11 -> 4e11 phases each, then psq to 1e12
cd /mnt/project-files/map-sweep/ckpt
for i in 1 2 3 4; do /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/bin/phases $i 1000000000000 20000000000 c_ph$i.ck >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/c_ph$i.log 2>&1; done
/tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/bin/psq 3000000000000 100000000000 c_psq.ck >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/c_psq.log 2>&1

#!/bin/bash
# worker 2: two-big-number C maps (redmaps), from their 16 Nov checkpoints
cd /mnt/project-files/map-sweep/ckpt
/tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/bin/redmaps rc 40000000 1000000 c_map_rc.ck >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/c_rc.log 2>&1
/tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/bin/redmaps rb 40000000 1000000 c_map_rb.ck >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/c_rb.log 2>&1
/tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/bin/redmaps re0 50000000 1000000 c_map_re0.ck >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/c_re0.log 2>&1
/tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/bin/redmaps re1 16000000 1000000 c_map_re1.ck >> /tmp/claude-0/-home-user/9450f8a0-e678-5a77-ab5c-092813956651/scratchpad/logs/c_re1.log 2>&1

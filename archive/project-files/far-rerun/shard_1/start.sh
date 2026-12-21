#!/bin/bash
pgrep -f 'driver.py.*shard_1' >/dev/null && exit 0
cd /home/user
nohup python3 -I /mnt/project-files/far-rerun/driver.py /home/user/TM/main.exe /mnt/project-files/BB6_holdouts_608.txt /mnt/project-files/far-rerun/actions_default.txt /mnt/project-files/far-rerun/actions_ext.txt /mnt/project-files/far-rerun/shard_1 --shard 1/6 --procs 4 --chunk 4 >> /mnt/project-files/far-rerun/shard_1/driver.log 2>&1 &

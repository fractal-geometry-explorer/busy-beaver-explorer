#!/bin/bash
cd /home/user/busy-beaver-explorer/tools/hpre
( while sleep 300; do cp /home/user/ms/grid.jsonl /mnt/project-files/modscreen-31/grid.jsonl; done ) &
CP=$!
NPROC=4 TL=15 timeout 1680 python3 grid.py /home/user/ms/grid.jsonl
kill $CP; cp /home/user/ms/grid.jsonl /mnt/project-files/modscreen-31/grid.jsonl; wc -l /home/user/ms/grid.jsonl

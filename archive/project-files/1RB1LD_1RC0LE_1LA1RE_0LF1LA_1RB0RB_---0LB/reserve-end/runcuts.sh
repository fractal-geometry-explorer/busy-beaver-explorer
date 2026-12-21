#!/bin/bash
# run each cut experiment until its first event (+3 turns), 4 at a time
cd /home/user/w
ls cut/init_*.txt | xargs -P 4 -I{} sh -c 'f={}; o=${f%.txt}.out; STOPEV=3 ./fastturn $f 3000000000 100000000 60 > $o 2>&1'

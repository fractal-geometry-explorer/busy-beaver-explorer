#!/bin/bash
# segA.sh P N: count near-boundary starts over passes [P, P+N) of the real orbit (resumable: skips finished segments)
cd /mnt/project-files/1RB0RC_1LC1RE_1RA1LD_0LC0LA_1RF1RD_---0RD/calib
[ -s segA/$1.txt ] && exit 0
L=../crun/run.log; grep -q "^at $1 " $L || L=hunt1.log
bash mkstate.sh $L $1 st/$1.txt && /tmp/claude-0/ncal st/$1.txt $2 segA/$1.tmp && mv segA/$1.tmp segA/$1.txt

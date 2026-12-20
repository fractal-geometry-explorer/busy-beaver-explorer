#!/bin/bash
# usage: run1e7.sh start end  -- appends results; stops when /home/claude/STOP1e7 exists
for i in $(seq $1 $2); do
  [ -e /home/claude/STOP1e7 ] && exit 0
  TAPEHALF=150000000 /home/claude/tm0big 10000000 1 300 $i | grep '^M' >> /home/claude/h_1e7.txt
done

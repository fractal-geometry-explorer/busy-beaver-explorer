#!/bin/bash
# Resume the long run from the last STATE line of run.log (or start it). Safe to call again: does nothing if it runs.
D=/mnt/project-files/notes/1RB1LD_0RC0RF-longrun
pgrep -x pr2 >/dev/null && { echo running; exit 0; }
mkdir -p /home/user/work/long && gcc -O3 -march=native -o /home/user/work/long/pr2 $D/pr2.c || exit 1
# last checkpoint: a CKPT line (every 2^33 events), or an event line with its STATE line
last=$(grep -n "^CKPT\|^STATE" $D/run.log | tail -1)
if echo "$last" | grep -q CKPT; then ev=$(echo "$last" | cut -d' ' -f2); st=$(echo "$last" | cut -d' ' -f3-)
else ev=$(grep "^event" $D/run.log | tail -1 | sed 's/^event \([0-9]*\):.*/\1/'); st=$(grep "^STATE" $D/run.log | tail -1 | sed 's/^STATE \[\(.*\)\] 0$/\1/; s/,//g'); fi
cd /home/user/work/long
if [ -n "$ev" ] && [ -n "$st" ]; then nohup ./pr2 2e13 $ev $st >> $D/run.log 2>&1 &
else nohup ./pr2 2e13 >> $D/run.log 2>&1 & fi
echo started from "$ev"

#!/bin/bash
# Rerun redo.txt machines (memory cap / recursion crashes): 2 at a time, 9 GB cap, 2 GB stack, recursion limit 1e7.
cd /mnt/project-files/halt-hunt/regaccel/long2/
N=${1:-2}; SEC=${2:-3600}
touch long3.jsonl
python3 - "$N" > todo3.txt <<'P'
import json,sys
done={json.loads(l)['machine'] for l in open('long3.jsonl') if l.strip()}
todo=[l.split() for l in open('redo.txt') if l.split()[0] not in done]
for m,o,k in todo[:int(sys.argv[1])]: print(m,o,k)
P
awk '{print $1, $2, $3}' todo3.txt | STACK_MB=2048 RECLIM=10000000 xargs -P 2 -L 1 sh -c 'ulimit -v 9000000; python3 run1.py "$0" "$1" "$2" '"$SEC"' long3.jsonl >> progress3.log 2>&1'
echo "chunk done $(wc -l < long3.jsonl) of $(wc -l < redo.txt)" >> progress3.log

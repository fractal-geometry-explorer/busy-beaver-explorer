#!/bin/bash
# Run the next N machines of list88.txt not yet in long2.jsonl, SEC seconds each, 4 at a time.
cd /mnt/project-files/halt-hunt/regaccel/long2/
N=${1:-8}; SEC=${2:-3600}
touch long2.jsonl
python3 - "$N" > todo.txt <<'P'
import json,sys
done={json.loads(l)['machine'] for l in open('long2.jsonl') if l.strip()}|{l.strip() for l in open('skip.txt')}
todo=[l.split() for l in open('list88.txt') if l.split()[0] not in done]
for m,o,k in todo[:int(sys.argv[1])]: print(m,o,k)
P
awk '{print $1, $2, $3}' todo.txt | xargs -P 4 -L 1 sh -c 'ulimit -v 3500000; python3 run1.py "$0" "$1" "$2" '"$SEC"' long2.jsonl >> progress.log 2>&1'
echo "chunk done $(wc -l < long2.jsonl) of 88" >> progress.log

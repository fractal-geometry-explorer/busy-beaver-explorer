#!/bin/sh
# Run from the repository root.  About 4 minutes on 4 cores for the 608 machines at 3*10^8 steps.
# ./tools/mutant-neighbours/run.sh [MACHINE ...]   (machines: restrict the decided side, e.g. a newly proved one)
set -e
D=tools/mutant-neighbours; T=${TMPDIR:-/tmp}/mutant-neighbours; mkdir -p $T
gcc -O2 -o $T/tuse $D/tuse.c
python3 -c "import json;print('\n'.join(sorted(json.load(open('holdouts/external.json'))['machines'])))" \
  | xargs -P4 -I{} sh -c "$T/tuse {} 300000000 > $T/use_{}.txt"
cat $T/use_1RB*.txt > $T/use.txt; rm $T/use_1RB*.txt
python3 $D/near.py $T/use.txt "$@"

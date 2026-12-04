#!/bin/bash
# one machine through the weighted closed-set decider configs; prints NONHALT if a certificate closes and checks
D=$(cd "$(dirname "$0")" && pwd); m=$1; cd=$(mktemp -d)
for cfg in "1 1 3 99" "2 2 2 99" "1 3 1 2" "3 1 1 2" "2 3 1 2" "3 2 1 2" ${FULL:+"3 3 1 2" "2 4 1 2" "4 2 1 2"}; do
  set -- $cfg
  r=$(echo $m | MAXNZ=$4 $D/wfar /dev/stdin $1 $2 $3 4 20000 0 $cd 2>/dev/null)
  echo "$r"
  if [[ $r == CLOSED* ]]; then python3 $D/wcheck.py --sim 100000 $cd/$m.wcert && echo NONHALT; exit 0; fi
done
echo UNKNOWN

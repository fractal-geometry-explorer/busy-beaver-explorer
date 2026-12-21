#!/bin/bash
cd /home/user/busy-beaver-explorer/tools/hpre
END=$((SECONDS+1650)); for n in $(python3 -c "
from allmodels import MODELS; from newmodels import NEW
print(' '.join(m['name'] for m in MODELS+NEW if 'py' in m))"); do
  [ $SECONDS -gt $END ] && break; grep -q "\"$n\"" /home/user/ms/empres.jsonl 2>/dev/null && continue
  timeout 400 python3 empres.py /home/user/ms/empres.jsonl "$n" || echo "TIMEOUT $n" >> /home/user/ms/empres.timeouts
done
cp /home/user/ms/empres.jsonl /mnt/project-files/modscreen-31/empres.jsonl; wc -l /home/user/ms/empres.jsonl

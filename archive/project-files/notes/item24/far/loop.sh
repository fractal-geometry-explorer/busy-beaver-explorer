#!/bin/bash
# grammar saturation loop
export HS='|0|00|000|001|0011|01|011|1|11|111' SS='0|1|11'
for it in $(seq 1 12); do
  python3 /mnt/project-files/notes/item24/far/mkdfa.py 1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB /tmp/i24/g.dfa >/dev/null
  r=$(/tmp/i24/chk /tmp/i24/g.dfa 100000000 | tail -1)
  s=$(/tmp/i24/reswap /tmp/i24/g.dfa 300 20000 50 | tail -1)
  echo "it $it HS=$HS SS=$SS :: $r :: $s"
  # add new H / S from sink words
  read HS SS < <(python3 - <<'PY'
import os
HS=set(os.environ['HS'].split('|')); SS=set(os.environ['SS'].split('|'))
for w in open('/tmp/i24/sinkwords.txt'):
    w=w.strip(); parts=w.split('A')
    if len(parts)==1: HS.add(parts[0]); continue
    HS.add(parts[0])
    for s in parts[1:-1]: SS.add(s)
    if parts[-1]: SS.add(parts[-1])  # tail before blanks: treat as separator (approx)
print('|'.join(sorted(HS)),'|'.join(sorted(SS)))
PY
)
  export HS SS
done

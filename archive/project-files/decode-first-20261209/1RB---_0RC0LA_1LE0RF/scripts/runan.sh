#!/bin/bash
# usage: runan.sh UNITS TAIL MAXSTEPS
./xs "$1" "$2" "$3" | python3 -c "
import sys,re
for line in sys.stdin:
    head,_,w=line.partition(': ')
    w=w.strip()
    out=[];i=0
    for m in re.finditer(r'(?:10){5,}',w):
        out.append(w[i:m.start()]); out.append(' (10)^%d '%(len(m.group(0))//2)); i=m.end()
    out.append(w[i:]); print(head,''.join(out)[:300])
"

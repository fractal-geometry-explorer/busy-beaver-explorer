from g import *
import sys
tests = sys.argv[1:]
for r in tests:
    rr = ''.join(Dw(int(t[1:])) if t[0]=='D' else t for t in r.split())
    q,s,n,h = call(rr)
    if s is None: print(r,'->',q,n); continue
    if q=='B' and s[0]=='1': print(f'{r:30s} -> L  {parse(s[1:])}   ({n})')
    elif q=='C' and s[:3]=='100': print(f'{r:30s} -> J  {parse(s[3:])}   ({n})')
    else: print(f'{r:30s} -> {q} {s[:30]} ({n})')

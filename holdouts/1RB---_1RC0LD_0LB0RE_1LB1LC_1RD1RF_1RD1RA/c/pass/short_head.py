#!/usr/bin/env python3
"""The step from the short head directly in front of the tail, a^2 b 0 a b^c 1, for c = 0 .. N-1, against the formulas of the
README by c modulo 4; for c = 2 modulo 4 the result forms are counted by c modulo 16. usage: short_head.py [N]
(N = 3000 takes about 6 minutes; needs ./one_step, see pass_model.py)"""
import collections, sys
from pass_model import sim
N = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
out=sim(['aab0a'+'b'*c+'1' for c in range(N)])
ok=collections.Counter(); tot=collections.Counter(); forms=collections.Counter()
import re
for c,o in enumerate(out):
    r=c%4; tot[r]+=1
    if r==3: ok[r]+= o=='0a'+'b'*(c+3)+'1'
    elif r==0: ok[r]+= o=='0aab0a'+'b'*(c+1)+'1'
    elif r==1:
        j=(c-1)//4; ok[r]+= o=='0aab'+'a'*(3+(9*j+1)//2)+'0a'+'b'*j+'1'
    else: forms[(c%16, re.sub(r'(a|b)\1+',r'\1+',o))]+=1
print('exact, of cases, for c mod 4 = 0, 1, 3:', {r:(ok[r],tot[r]) for r in (0,1,3)})
print('c mod 4 = 2: (c mod 16, form of the result): count')
for k,v in sorted(forms.items()): print(k,v)

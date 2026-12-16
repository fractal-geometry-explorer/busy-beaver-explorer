# exact Long49-style price per round: D halves, o adds 0, digit b: 2a+4+7b, end 01: 3
import sys
from fractions import Fraction as F
from model import *
import math
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:]); N=int(sys.argv[1])
def price(Z):
    p=F(3)
    for x in reversed(Z[:-1]):
        if x=='1110': p=p/2
        elif x=='01110': pass
        elif x=='000': p=2*p+4
        elif x=='010': p=2*p+11
        else: return None
    return p
for r in range(N):
    Z=applyP(Z); Z=tok(''.join(Z).rstrip('0'))
    if Z[-1]!='01': continue
    p=price(Z)
    if p is None: continue
    j=len(Z)-1
    while j>0 and Z[j-1] in ('000','010'): j-=1
    D=sum(x=='1110' for x in Z[:j]); d=sum(x in('000','010') for x in Z[:j])
    print(r, float(p), round(math.log2(float(p)/7),3), len(Z)-1-j-(D-d), flush=True)

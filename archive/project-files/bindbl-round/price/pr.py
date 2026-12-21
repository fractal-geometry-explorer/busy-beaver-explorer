import sys
from fractions import Fraction as F
from model import *
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:])
def price(Z, co, cd, b1, ce):
    p=F(ce)
    for x in reversed(Z[:-1]):
        if x=='1110' or x=='0110': p=p/2
        elif x=='01110': p=p+co
        elif x in ('000','0'): p=2*p+cd
        elif x in ('010','01'): p=2*p+cd+b1
        else: p=p
    return p
N=int(sys.argv[1]); P=[]
for r in range(N):
    Z=applyP(Z); Z=tok(''.join(Z).rstrip('0'))
    if r%int(sys.argv[2])==0:
        print(r, len(Z), *[round(float(price(Z,*c)),3) for c in [(0,4,7,3),(0,1,1,1),(0,0,1,1),(0,0,0,1)]])

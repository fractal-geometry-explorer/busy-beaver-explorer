from ws import *
from cost import conv, excprof
from fractions import Fraction as F
import math
from val import Val
f12="DoDDoDoDDDDDoDDoDoiiDoioiiiDDoiiiiiiii"
w=Pre+list(f12)+I0
prev=None
for e in range(12,36):
    X=list(w); pure_carry(X,0,2047)
    T=[('D' if t=='D' else 'd') for t in w]
    eW=excprof(w)
    k=len(w)
    while w[k-1]!='D': k-=1
    if prev:
        cp=0
        while cp<min(len(prev),len(T)) and prev[cp]==T[cp]: cp+=1
    else: cp=40
    mx=max(eW[j] for j in range(cp,k)) if cp<k else None
    # F top zeros: bits of w at weights -1..-8 in F
    bits=''.join(w[j] for j in range(len(w)-17-10,len(w)-17))
    v=Val(w)
    print(e,'settled types',cp,'maxexc beyond settled in G',mx,'S beyond settled %.3g'%float(sum(F(2)**eW[j] for j in range(cp,k))),'F top10',bits,'frac %.10f'%float(v-122873))
    prev=T
    w,fl=epoch(w)

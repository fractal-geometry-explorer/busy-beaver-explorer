import sys
from model import *
ws=[l.split()[1] for l in open('kw.txt') if len(l.split())>1]
Z=tok(ws[1][4:]); N=int(sys.argv[1])
for r in range(N):
    Z=applyP(Z); Z=tok(''.join(Z).rstrip('0'))
    j=len(Z)-1
    while j>0 and Z[j-1] in ('000','010'): j-=1
    nb=len(Z)-1-j
    mid=Z[:j]
    D=sum(x=='1110' for x in mid); d=sum(x in('000','010') for x in mid); o=sum(x=='01110' for x in mid)
    fr=[x for x in Z if x not in ('1110','01110','000','010')]
    print(r,len(Z),nb,D,d,o,D-d,nb-(D-d),' '.join(fr),flush=True)

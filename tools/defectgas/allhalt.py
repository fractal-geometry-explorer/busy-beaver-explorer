import sys,itertools
from tm import parse
from ptable import travel_sets, experiment, embed
M=sys.argv[1];maxl=int(sys.argv[2])
T=parse(M);TR,TL=travel_sets(T)
def is_cluster(w,G=4):
    if w[0]!=w[1] or w[-1]!=w[-2]: return False
    clean=0
    for i in range(len(w)-1):
        if w[i]!=w[i+1]:
            clean+=1
            if clean>=G: return False
        else: clean=0
    return True
H=[]
for L in range(2,maxl+1):
    for t in itertools.product('01',repeat=L):
        w=''.join(t)
        if w[0]=='1' and False: pass
        if not is_cluster(w): continue
        for dd in (1,-1):
            got=set()
            for j in range(4):
                x0=-120-j if dd==1 else len(w)+120+j
                tt=embed(w,400);r=tt[x0]
                for s in range(6):
                    if (s,r) not in (TR if dd==1 else TL): continue
                    e=experiment(T,TR,TL,w,dd,x0,s)
                    if e['arrive'] and e['halt']:
                        got.add('ABCDEF'[e['arrive'][0]])
            for a in got: H.append(('R' if dd==1 else 'L',w,a))
for h in H: print(*h)

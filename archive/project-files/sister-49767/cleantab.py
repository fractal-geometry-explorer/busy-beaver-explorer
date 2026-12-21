import sys, random, collections, canon, val
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LC_0RC0RB_1LD0LA_1LE---_1LF0LA_1LA0LB/py')
import map as Mp
random.seed(int(sys.argv[1])); T=int(sys.argv[2]); B=int(sys.argv[3])
tab=collections.defaultdict(collections.Counter); nonaff=collections.Counter()
for t in range(T):
    H=random.choice(val.HD); N=random.getrandbits(B)|(1<<B); n=3
    if Mp.walk(val.HD.index(H),N)[0]>=Mp.OUT: continue
    o,r=canon.visits(H,n,N)
    cl=[x for x in o if x[4] in('=','-1') and x[5] is not None]
    for a,b in zip(cl,cl[1:]):
        s1,q1,suf1,h1,tag1,nv1,V1=a; s2,q2,suf2,h2,tag2,nv2,V2=b
        D1=(1<<nv1)-V1; D2=(1<<nv2)-V2
        dig=bin(N>>q1)[2:].zfill(64)[-(q2-q1):] if q2>q1 else ''
        e=D2-(D1<<(nv2-nv1))
        key=(suf1,'H%d'%(5+2*h1),tag1)
        tab[key][(dig,suf2,'H%d'%(5+2*h2),tag2,nv2-nv1,e)]+=1
for k in sorted(tab):
    print(k)
    for v,c in sorted(tab[k].items(), key=lambda x:(len(x[0][0]),x[0])):
        print("    digits(top..low)=%-12s -> %4s/%s rest%-2s dn=%-3d e=%d   x%d"%(v+(c,)))

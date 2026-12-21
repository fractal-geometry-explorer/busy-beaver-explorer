import sys, random, collections; sys.path.insert(0,'.')
from group_macro import *
seed=int(sys.argv[1]); N=int(sys.argv[2]); K=int(sys.argv[3])
rnd=random.Random(seed); alpha=[(2,1),(2,3),(2,5),(3,4),(4,3)]
ARR=collections.Counter(); shown=0
def ys_(Y): return ystr(Y)
for t in range(N):
    gs=[]
    for i in range(rnd.randint(1,6)):
        gs.append(rnd.choice(alpha)); gs+=[(2,2)]*rnd.randint(0,3)
    e=rnd.choice([1,3]); Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    watch=None; last_ovf=-5
    for k in range(K):
        r=core(gs)
        ys=ystr(Y)
        if watch is not None:
            Fo, hist = watch
            if ys.endswith(Fo): hist.append(ys[:len(ys)-len(Fo)][-12:])
            else:
                # arrival: the inner front has eaten into F_outer
                # find how much of Fo remains: common suffix
                i=0
                while i<min(len(ys),len(Fo)) and ys[-1-i]==Fo[-1-i]: i+=1
                key=(hist[-1] if hist else '', Fo[:16], ys[:len(ys)-i][-12:]+'|'+ys[len(ys)-i:][:12], len(Fo)-i)
                ARR[key]+=1
                if shown<6: print('ARRIVAL', key); shown+=1
                watch=None
        if r[0]=='ok': gs,Y,st=end_transition(r[1],Y)
        elif r[0]=='overflow':
            _,pre,g=r
            normal = ys=='_' or ys[:-1]=='01'*(len(ys[:-1])//2)
            if not normal and not (g==(1,1) and not pre and last_ovf==k-1) and watch is None:
                watch=(ys,[])
            last_ovf=k
            gs,Y,st=overflow(pre,g,Y)
        elif r[0]=='Eend':
            _,P,rr=r
            reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2); gs=ng+rr[2:]
        else: print('stuck'); break
print('distinct arrivals',len(ARR))
for kk,n in ARR.most_common(40): print(n,kk)

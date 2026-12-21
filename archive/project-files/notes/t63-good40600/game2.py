# BFS: cells left of p explicit; adversary returns head at p-1 in any allowed state; find Bad, print path summary
import sys
from collections import deque
from game import T, alt
def run(r0,r1,returns,maxn=3*10**6,maxlen=None):
    tape=alt(0,r0); tape+=alt(tape[-1],r1)
    maxlen=maxlen or len(tape)+60
    start=(tuple(tape),0,0); par={start:None}; dq=deque([start]); n=0
    while dq:
        c=dq.popleft(); tp,h,st=c; n+=1
        if n>maxn: return 'budget',n
        tp=list(tp)
        if st in (0,1) and tp[h]==1 and not any(tp[:h]):
            p=[];x=c
            while x: p.append(x); x=par[x]
            return 'BAD',len(p),p[::-1]
        t=T[(st,tp[h])]
        if t is None: continue
        w,d,s2=t; tp[h]=w; h2=h+d
        if h2<0: tp=[0]+tp; h2=0
        if len(tp)>maxlen: continue
        nxt=[]
        if h2>=len(tp): nxt=[(tuple(tp),len(tp)-1,r) for r in returns]
        else: nxt=[(tuple(tp),h2,s2)]
        for x in nxt:
            if x not in par: par[x]=c; dq.append(x)
    return 'safe',n
if __name__=='__main__':
    r0,r1=int(sys.argv[1]),int(sys.argv[2]); rets=[ 'ABCDEF'.index(ch) for ch in sys.argv[3]]
    res=run(r0,r1,rets)
    print(res[:2])
    if res[0]=='BAD':
        p=res[2]; L=len(p[0][0])
        # print adversary returns and r0 evolution
        prev=None
        for (tp,h,st) in p:
            if h==len(tp)-1 and prev and prev[1]==len(prev[0])-1: pass
        rets=[(i,'ABCDEF'[st]) for i,(tp,h,st) in enumerate(p) if i>0 and h==len(tp)-1 and p[i-1][1]==len(p[i-1][0])-1]
        print('returns',len(rets),rets[:40])

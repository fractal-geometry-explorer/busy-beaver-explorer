"""Canonical lettering of a side (flushed cells): fewest uncovered cells, then the most letters (shortest closed
letters). Prints, at each overflow, both sides as run-length words over letters, with pending visits applied."""
import sys, time, math, copy
from lazy6 import Batched6
def canon(S, cells):
    n=len(cells); BIG=1<<60; cost=[BIG]*(n+1); prev=[None]*(n+1); cost[0]=0
    for i in range(n):
        if cost[i]==BIG: continue
        if cost[i]+1000<cost[i+1]: cost[i+1]=cost[i]+1000; prev[i+1]=(i,0)
        for m in S.lens:
            j=i+m
            if j>n: break
            if cost[i]-1<cost[j] and tuple(cells[i:j]) in S.closed: cost[j]=cost[i]-1; prev[j]=(i,1)
    out=[]; j=n
    while j: i,l=prev[j]; out.append(''.join(map(str,cells[i:j])) if l else '['+''.join(map(str,cells[i:j]))+']'); j=i
    out.reverse()
    # run-length
    rl=[]
    for x in out:
        if rl and rl[-1][0]==x: rl[-1][1]+=1
        else: rl.append([x,1])
    return ' '.join(x if k==1 else '%s*%d'%(x,k) for x,k in rl)
def cellsof(S):
    T=copy.deepcopy(S); T.flush()
    c=list(T.C)+[x for cc,_ in T.tail for x in cc]
    while c and c[-1]==0: c.pop()
    return c
if __name__=='__main__':
    sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
    tm,a,b,N=sys.argv[1],sp(sys.argv[2]),sp(sys.argv[3]),int(sys.argv[4]); side=sys.argv[5] if len(sys.argv)>5 else None
    z=Batched6(tm,a,b); last=(0,0); k=0; MAXC=int(sys.argv[6]) if len(sys.argv)>6 else 3000
    while k<N:
        if z.run_batched(50): print('HALT'); break
        o=(z.Ls.overflows,z.Rs.overflows)
        if o!=last:
            trig='L' if o[0]!=last[0] else 'R'; last=o
            if side and trig!=side: continue
            k+=1
            lg=round(math.log10(max(1,z.steps+z.Ls.raw+z.Rs.raw)),1)
            try:
                cl=cellsof(z.Ls); cr=cellsof(z.Rs)
            except Exception as e: print(o,'too big',e); continue
            if len(cl)>MAXC or len(cr)>MAXC: print(o,'cells',len(cl),len(cr)); continue
            print(o,trig,'ABCDEF'[z.q],z.h,'log10',lg,'cells',len(cl),len(cr))
            print('   L',canon(z.Ls,cl)); print('   R',canon(z.Rs,cr),flush=True)

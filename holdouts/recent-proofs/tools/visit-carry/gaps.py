import sys,time; sys.path.insert(0,'.')
from closed import rules, closed, s
from lazy5 import Batched
def gapparse(cells, Cl):
    n=len(cells); INF=10**9; cost=[INF]*(n+1); prev=[None]*(n+1); cost[0]=0
    L=sorted(Cl,key=len)
    for i in range(n):
        if cost[i]==INF: continue
        if cost[i]+1<cost[i+1]: cost[i+1]=cost[i]+1; prev[i+1]=(i,None)
        for w in L:
            j=i+len(w)
            if j<=n and tuple(cells[i:j])==w and cost[i]<cost[j]: cost[j]=cost[i]; prev[j]=(i,w)
    out=[]; j=n
    while j: i,w=prev[j]; out.append(w if w else cells[i]); j=i
    out.reverse()
    # compress: letters as strings, gaps as [x]
    seg=[]; 
    for x in out:
        if isinstance(x,tuple): seg.append(s(x))
        else:
            if seg and seg[-1].startswith('['): seg[-1]=seg[-1][:-1]+str(x)+']'
            else: seg.append('[%d]'%x)
    return cost[n], seg
if __name__=='__main__':
    tm,ls,rs,secs=sys.argv[1],sys.argv[2],sys.argv[3],float(sys.argv[4])
    sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
    z=Batched(tm,sp(ls),sp(rs)); t=time.time()
    while time.time()-t<secs: z.run_batched(2000)
    z.Ls.flush(); z.Rs.flush()
    print(tm)
    for nm,S in (('L',z.Ls),('R',z.Rs)):
        R=rules(tm,'ABCDEF'[S.F],'ABCDEF'[S.B],S.inw,8); Cl=closed(R)
        cells=list(S.C)+[x for c,_ in S.tail for x in c]
        while cells and cells[-1]==0: cells.pop()
        c,seg=gapparse(cells,Cl)
        gaps=[(i,x) for i,x in enumerate(seg) if x.startswith('[')]
        print(' ',nm,'cells',len(cells),'gap cells',c,'gaps',len(gaps))
        # show neighbourhoods of gaps
        for i,x in gaps[:12]: print('    ',' '.join(seg[max(0,i-4):i+5]))

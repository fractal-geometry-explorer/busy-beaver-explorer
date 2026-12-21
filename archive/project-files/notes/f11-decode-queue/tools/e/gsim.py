import sys, itertools
import sweepmap as S
M='1RB0RF_1LC1RD_1LA1LC_1RA1RE_0RB0LD_---0LC'
T=S.parse(M); rt='D'
def gsim(blocks,t,lead=40,maxsteps=10**6):
    cells=[]
    for k in blocks: cells+=[1]*k+[0]
    cells+=[1]*t
    off=lead; tp={i+off:c for i,c in enumerate(cells)}; p=len(cells)+off; start=p; st=rt; n=0; minp=p
    while True:
        tr=T[(st,tp.get(p,0))]
        if tr is None: return ('HALT',n)
        w,d,st=tr; tp[p]=w; p+=d; n+=1; minp=min(minp,p)
        if n>maxsteps or p<2: return ('left',n)
        if st==rt and p>start and tp.get(p,0)==0 and tp.get(p+1,0)==0 and tp.get(p+2,0)==0 and tp.get(p-1,0)==1:
            break
    s=''.join(str(tp.get(i,0)) for i in range(0,p))
    k=len(s)-len(s.lstrip('0'))
    parts=s.lstrip('0').split('0')
    return (p-start, k-off, [len(x) for x in parts], n)
if __name__=='__main__':
    for t in range(1,8):
        for bl in [[2,2,2,2,2,2],[5,2,2,2,2,2],[2,2,2,2,2,5],[2,2,2,2,5,2],[2,2,2,2,3,2],[2,2,2,2,2,4],[2,2,2,2,2,3]]:
            print(t,bl,gsim([2]*8+bl,t))

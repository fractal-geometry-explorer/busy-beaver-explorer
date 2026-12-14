"""Integer-carry screen: for each machine and each visit system (F,B,side), closed letters (words <= 7 whose visit
orbit V(cX)=c'V^k(X) stays among words with rules), then how much of the real half-tapes entered in state F the
letters cover (shortest-gap parse). Output one JSON line per machine with the best systems."""
import sys, json, itertools, subprocess
from fractions import Fraction
def parse(tm):
    T={}
    for s,row in enumerate(tm.split('_')):
        for b in (0,1):
            t=row[3*b:3*b+3]
            T[(s,b)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
def visit(T,w,F,B,inw,limit=3000):
    tape=list(w); p=0; s=F; k=0; n=len(w)
    for _ in range(limit):
        if p==n:
            if s!=F: return None
            k+=1; p=n-1; s=B; continue
        if p<0: return (tuple(tape),k) if s==B else None
        tr=T[(s,tape[p])]
        if tr is None: return None
        tape[p]=tr[0]; p+=tr[1]*inw; s=tr[2]
    return None
def closed(R):
    out={}
    for w in R:
        x=w; seen=[]; ok=True
        while x not in seen:
            if x not in R: ok=False; break
            seen.append(x); x=R[x][0]
        if ok:
            cyc=seen[seen.index(x):]; out[w]=Fraction(sum(R[y][1] for y in cyc),len(cyc))
    return out
def gapcost(cells,L):
    n=len(cells); INF=10**9; cost=[INF]*(n+1); cost[0]=0; cnt=[0]*(n+1)
    for i in range(n):
        if cost[i]==INF: continue
        if cost[i]+1<cost[i+1]: cost[i+1]=cost[i]+1
        for w in L:
            j=i+len(w)
            if j<=n and tuple(cells[i:j])==w and cost[i]<cost[j]: cost[j]=cost[i]
    return cost[n]
def screen(tm,N=20000000,K=12,maxw=7):
    out=subprocess.run([__import__('os').path.join(__import__('os').path.dirname(__file__) or '.','snap'),tm,str(N),str(K)],capture_output=True,text=True).stdout.split('\n')
    snaps={}
    for l in out:
        if l.startswith('S '):
            _,k,t,st,d,*w=l.split(' '); cells=tuple(int(x) for x in (w[0] if w else ''))
            snaps.setdefault((st,d),[]).append((int(k),cells))
    T=parse(tm); res=[]
    for (Fs,d),L in snaps.items():
        if max(len(c) for _,c in L)<30: continue
        F=ord(Fs)-65; inw=1 if d=='R' else -1
        for B in range(6):
            R={}
            for n in range(1,maxw+1):
                for w in itertools.product((0,1),repeat=n):
                    r=visit(T,w,F,B,inw)
                    if r: R[w]=r
            Cl=closed(R)
            if not Cl or not any(v>0 for v in Cl.values()): continue
            Ls=sorted(Cl,key=len)
            # coverage on the last 4 samples
            tot=gap=0
            for k,c in L[-4:]:
                c=list(c)
                while c and c[-1]==0: c.pop()
                tot+=len(c); gap+=gapcost(c,Ls)
            if tot==0: continue
            amp=sorted({str(v) for v in Cl.values() if v>1}); dig=sorted({str(v) for v in Cl.values() if 0<v<1})
            one=any(v==1 for v in Cl.values())
            res.append(dict(F=Fs,B=chr(65+B),side=d,cells=tot,cov=round(1-gap/tot,3),nclosed=len(Cl),amp=amp,dig=dig,
                            irr=sorted([''.join(map(str,w))+':'+str(Cl[w]) for w in Cl if len(w)<=4])[:14]))
    res.sort(key=lambda r:-r['cov']*r['cells'])
    return res
if __name__=='__main__':
    tm=sys.argv[1]
    r=screen(tm)
    print(json.dumps(dict(tm=tm,best=r[:6])))

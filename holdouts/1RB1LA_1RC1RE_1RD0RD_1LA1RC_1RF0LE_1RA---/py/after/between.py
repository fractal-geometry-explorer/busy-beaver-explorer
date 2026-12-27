"""Compare midR, midE and midC of lean/Shield.lean with the real run: what stands between the first and the second new stock.

The real row is followed as by `after.py stocks 452211`.  At the last gap before the time is over the tape is cut at the first two stocks of more than 10^18 words, and the lists of
the Lean file are written out and compared with it.  The largest gap must have more than 10^34 cells, so that the seven stocks of the README stand there.

usage: python3 between.py [SECONDS]     (default 240)
"""
import os,re,sys
from after import *
WL='11010101'
def lean_tape():
    s=open(os.path.join(HERE,'..','..','lean','Shield.lean')).read(); cells=lambda n,x: ''.join('1' if int(x,16)>>i&1 else '0' for i in range(int(n)))
    M={m[1]:[cells(*x) for x in re.findall(r'bs\s+(\d+)\s+(0x\w+)',m[2])] for m in re.finditer(r'def (ms\d+) : Mark := ⟨(.*?)⟩',s,re.S)}
    I={m[1]:cells(m[2],m[3]) for m in re.finditer(r'def (is\d+|midE|midR) : List Bool :=\s+bs\s+(\d+)\s+(0x\w+)',s)}
    c=s[s.index('def midC'):]; c=c[:c.index(']')]; T=[]; v=[]
    for a in re.finditer(r'\.lev\s+(\w+)\s+(\d+)\s+(\d+)|\.ink\s+(\w+)\s+(\d+)',c):
        if a[1]: T.append((int(a[3])+1,M[a[1]][int(a[2])])); v.append(int(a[2]))
        else: T.append((int(a[5])+1,I[a[4]]))
    n=int(re.search(r'rep (\d+) wL \(app midE \(encG midC',s)[1]); return I['midR'],n,I['midE'],T,sum(d*4**i for i,d in enumerate(v)),len(v)
def join(T):
    """runs of u with fewer than 30 words as cells, so that both sides are cut the same way"""
    r=[[n,s] for n,s in T]
    for x in r:
        while x[1].startswith('110101'): x[0]+=1; x[1]=x[1][6:]
    return ''.join(('110101'*n if n<30 else '<%d>'%n)+s for n,s in r)
def compare(z,S,Bl):
    big=[]
    for i,((q,m),E) in enumerate(S):
        for (j,p),x in zip(m,E):
            if p==8 and x>10**18 and q[j-p:j] in '10101011'*2: big.append((i,j,p,int(x)))
    (a,ja,pa,_),(b,jb,pb,x)=big[:2]; R,n,e,T,v,L=lean_tape()
    q=S[b][0][0]; t=(q[:jb]+q[jb-pb:jb]*40+q[jb:])[::-1]; k=t.index(R)+len(R)
    w=(len(t)-k-len(e))//8+x-40; same=t.endswith(e) and t[k:len(t)-len(e)]==WL*((len(t)-k-len(e))//8)
    print('gap of','~1e%d'%(len(str(int(z)))-1),'cells;',len(big),'stocks of w with more than 10^18 words')
    print('second new stock:',w,'words, the same as in Lean' if same and w==n else 'words, NOT AS IN LEAN')
    run=[(int(Bl[i]),S[i][0][0][::-1]) for i in range(b-1,a,-1)]
    print('counter between the stocks:',L,'digits, value',v,'|','the same tape as in Lean' if join(run)==join(T) else 'NOT AS IN LEAN')
    print('packets that can cross the second stock before one gets through:',4**L-1-v)
if __name__=='__main__':
    r,B=collapse_start(os.path.join(HERE,'452211.txt')); ck=r.ck; best=[None]
    def ck2(z):
        ck(z); s=r.s
        if z>10**34 and (best[0] is None or best[0][0]!=s.pos+z):
            try: best[0]=(s.pos+z,z,*segs([(w,k) for w,k in s.L]))
            except Overlap: pass
    r.ck=ck2; way_back(r,B,float(sys.argv[1]) if len(sys.argv)>1 else 240,0); assert best[0],'not far enough, give it more time'
    compare(*best[0][1:])

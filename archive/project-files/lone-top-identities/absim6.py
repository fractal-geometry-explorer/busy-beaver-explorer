import sys,os; sys.path.insert(0,'.')
from absim import make
from logs import L
from law import runs
n=int(os.environ.get('NN','286')); Np=2*n+1; X=4**Np
def real(k):
    lg=L[k-1]; idx=[i for i,e in enumerate(lg) if e[0]=='over' and e[1][0]==Np]
    if not idx: return None
    j=idx[0]-1
    while lg[j][0] in ('gap','inc'): j-=1
    R=dict((nn,Js) for nn,Js in runs(lg))
    return [X-lg[i][3][1] for i in idx], lg[j][1][1], len(R.get(n,[])), lg[j][0]
ks=[k for k in range(1,len(L)+1) if real(k)]
print('passes at',Np,':',ks[:6],'...',ks[-3:])
# seed from the 3rd and 4th real passes
P=real(ks[2])[0]; us,land,m,kd=real(ks[3]); kind='A' if kd=='odd' else 'B'
S=make(n); out=[]; closest=(9,None)
for p in range(400):
    es,why=S['step'](kind,land,P)
    k=ks[3+p] if 3+p<len(ks) else None
    r=real(k)[0] if k else None
    # distance of the crossing value to X
    ws=list(P)+([-2,-(X//4)-2] if kind=='A' else [])
    if es and len(es)<len(ws):
        u=4*es[-1]-3*ws[len(es)]
        d=abs(u-X)/X
        if d<closest[0]: closest=(d,p,kind,len(es))
    out.append((kind,m-1,len(es),why,None if r is None else (r==es)))
    if not es: break
    land=-3*land+S['D'](kind,m-1); kind='B' if kind=='A' else 'A'; m+=1; P=es
print('passes simulated',len(out),'matches with real',sum(1 for o in out if o[4]),'mismatches',sum(1 for o in out if o[4] is False))
print('lengths',' '.join('%s%d'%(o[0],o[2]) for o in out))
print('whys',set(o[3] for o in out))
print('closest |u-X|/X at a pass end: %.4g (pass %s, %s, len %s)'%closest)

exec(open('exact.py').read())
import itertools, sys
BW=['0011','0001','0111']; V={'2*':0,'1*':1,'[0111]':2}
def state(X):
    s=show(X).split(); i=3
    while s[i].startswith('1'): i+=1
    f=s[i:]
    if f[0]!='2': return None
    j=1; ds=[]
    while j<len(f) and f[j] in V: ds.append(V[f[j]]); j+=1
    if not all(t=='[0110]' for t in f[j:]): return None
    return (len(ds), sum(d*3**i for i,d in enumerate(ds)), len(f)-j, i-3)
k=int(sys.argv[1]); fr=sys.argv[2] if len(sys.argv)>2 else '110001000101'
out=[]
for Nn in range(3**k):
    B=[(Nn//3**i)%3 for i in range(k)]
    far='1011'+''.join(BW[d] for d in B)+'0110'*6
    X=[int(c) for c in fr+'1001'*2+'1011'+'1000'+far]   # 1 1 2 0 | 2 B Z
    Y=[int(c) for c in fr+'1001'*4+far]
    for n in range(1500):
        X=sendx(4,X)[1]; Y=sendx(4,Y)[1]
    a=state(X); b=state(Y)
    if a is None: out.append((Nn,'?')); continue
    va=a[2]*3**a[0]+a[1]; vb=b[2]*3**b[0]+b[1]
    out.append((Nn, a, b))
print(out)

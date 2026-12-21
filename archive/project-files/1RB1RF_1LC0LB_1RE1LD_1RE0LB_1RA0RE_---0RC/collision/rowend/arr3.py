exec(open('exact.py').read())
import itertools, sys
from collections import Counter
BW=['0011','0001','0111']; V={'2*':0,'1*':1,'[0111]':2}
def state(X):
    s=show(X).split(); i=3
    while s[i].startswith('1'): i+=1
    f=s[i:]
    if not f or f[0]!='2': return None
    j=1; ds=[]
    while j<len(f) and f[j] in V: ds.append(V[f[j]]); j+=1
    if not all(t=='[0110]' for t in f[j:]): return None
    return (len(ds), sum(d*3**i for i,d in enumerate(ds)), len(f)-j)
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
Z=int(sys.argv[1]); res=Counter(); fails=[]
for F in fr:
 for k in range(0,5):
  for Nn in range(3**k):
    B=[(Nn//3**i)%3 for i in range(k)]
    X=[int(c) for c in F+'1001'*2+'1011'+'1000'+'1011'+''.join(BW[d] for d in B)+'0110'*Z]
    st=None
    for n in range(3000):
        r=sendx(4,X)
        if r[0]!='ok': st=('FAIL',r[0]); break
        X=r[1]
        if n>20:
            a=state(X)
            if a: st=a; break
    if st is None: fails.append((F,k,Nn,show(X)[:120])); res['unsettled']+=1
    elif st[0]=='FAIL': fails.append((F,k,Nn,st)); res['FAIL']+=1
    else: res[(k,st[0])]+=1
print(res)
for f in fails[:8]: print(f)

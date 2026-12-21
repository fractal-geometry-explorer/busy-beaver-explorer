exec(open('exact.py').read())
from collections import Counter
exec(open('arr3.py').read().split("fr=[")[0].split("def state")[1].join(["def state",""]) if False else "")
BW=['0011','0001','0111']; V={'2*':0,'1*':1,'[0111]':2}
def state(X):
    s=show(X).split(); i=3
    while i<len(s) and s[i].startswith('1'): i+=1
    f=s[i:]
    if not f or f[0]!='2': return None
    j=1; ds=[]
    while j<len(f) and f[j] in V: ds.append(V[f[j]]); j+=1
    if not all(t=='[0110]' for t in f[j:]): return None
    return (len(ds), sum(d*3**i for i,d in enumerate(ds)), len(f)-j)
fr=['110001000101','110011011101','110111011101','110001001101','110011000101','110111000101','110001011101','110011001101','110111001101']
res=Counter(); ex=[]
for F in fr:
  for s in range(0,6):
    X=[int(c) for c in F+'1001'*2+'1011'+'1000'+'1001'*s+'1000']
    st=None
    for n in range(2000):
        r=sendx(4,X)
        if r[0]!='ok': st='FAIL'; break
        X=r[1]
        if n>60 and n%9==0:
            a=state(X)
            if a: st=a[:2]; break
    res[str(st if st else 'unsettled')]+=1
    if not st or st=='FAIL': ex.append((F,s,show(X)[:150]))
print(res); [print(e) for e in ex[:6]]

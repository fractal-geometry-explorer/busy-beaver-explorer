exec(open('/tmp/w/units.py').read().split("lines=[")[0])
NAME={'2.5':'a','2.1':'b','3.4':'c','4.3':'d'}
L=[]
for l in open('/tmp/w/fr_tok.txt'):
    a,b=l.split('|'); a=a.split()
    L.append((int(a[0]),to_units(addw0([NAME.get(t,t) for t in a[1:]])),b.strip()))
ok=0;bad=[]
for (s0,x,r0),(s1,y,r1) in zip(L,L[1:]):
    p=None
    if x[-3:]==['w',0,'1.0']:
        q=upass(x[:-3]+['3.0'])
        if q: p=q[:-1]+['w',0,'1.0']
    if p==y: ok+=1
    else: bad.append((s0,x,y,p))
print('ok',ok,'bad',len(bad))
from collections import Counter
c=Counter()
for s0,x,y,p in bad:
    c[(tuple(x[-5:]),tuple(y[-5:]))]+=1
for k,v in c.most_common(40): print(v,k)

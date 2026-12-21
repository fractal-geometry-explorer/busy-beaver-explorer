import pickle, sys
from canon import canon
from collections import Counter, defaultdict
def chain(s):
    k=0
    while k<len(s) and s[k][0]==2: k+=1
    return k
def pred(s,r):
    a=r[0]; b=r[1] if len(r)>1 else None; R=r[2:]
    n,m=s[0]
    if a>=4 and b is not None and b>=2:
        return canon([(2*a-8,3),(n,m+3)]+s[1:]), [b-2]+R
    if a==1 and b is not None:
        return canon([(n,m+b+2)]+s[1:]), R
    if a==2 and b is not None and len(r)>2:
        return canon([(2*b-2,3),(2,0),(n,m+1)]+s[1:]), [r[2]-2]+r[3:]
    return None
def cls(x): return min(x,7) if x is not None else 'E'
E=[]
for f in sys.argv[1:]: E+=pickle.load(open(f,'rb'))
ok=0; bad=defaultdict(list); none=defaultdict(list)
for (s,r),o in E:
    p=pred(s,r)
    key=(cls(r[0]), cls(r[1] if len(r)>1 else None), min(s[0][0],4), 'ch' if chain(s) else '')
    if p is None: none[key].append(((s,r),o))
    elif (list(p[0]),list(p[1]))==(list(o[0]),list(o[1])): ok+=1
    else: bad[key].append(((s,r),o,p))
print('ok',ok,'bad',sum(map(len,bad.values())),'none',sum(map(len,none.values())))
for k,v in sorted(bad.items(),key=lambda x:-len(x[1]))[:15]: print('BAD',len(v),k,v[0])
for k,v in sorted(none.items(),key=lambda x:-len(x[1]))[:40]: print('NONE',len(v),k,v[0])

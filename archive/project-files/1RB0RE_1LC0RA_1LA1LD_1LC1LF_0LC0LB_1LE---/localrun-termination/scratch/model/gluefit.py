from rec2 import tm, norm
import itertools
from collections import defaultdict
def fit_glue(outer, inner, maxk=6, vals=6, cond=lambda Y: True):
    """outer(Y), inner(Y) -> fit outer as g(inner) per (q', min(l',6))."""
    data=defaultdict(list)
    for k in range(0,maxk+1):
        for Y in itertools.product(range(vals),repeat=k):
            Y=list(Y)
            if Y and Y[-1]==0: continue
            if not cond(Y): continue
            a=norm(outer(Y)); b=norm(inner(Y))
            if not isinstance(b,tuple): data[('HALTin',)].append((b,a)); continue
            data[(b[0],min(b[1],6))].append((b,a))
    for key in sorted(data, key=str):
        forms=set()
        for b,a in data[key]:
            if not isinstance(a,tuple): forms.add(('=>',a)); continue
            q,l,Y=b; q2,l2,Y2=a
            f=None
            for k in range(0,4):
                if Y2[k:]==Y:
                    f=(q2,'l%+d'%(l2-l) if k==0 else l2, tuple(Y2[:k]) if k==0 else ('pre',)+tuple(Y2[:k]))
                    # express pushed blocks relative to l
                    if k>0: f=(q2,l2,tuple('l%+d'%(v-l) if abs(v-l)<abs(v) and l>=6 else v for v in Y2[:k]))
                    break
            forms.add(f)
        print(key, len(data[key]), sorted(forms,key=str)[:4])
if __name__=='__main__':
    fit_glue(lambda Y: tm('E',2,5,Y), lambda Y: tm('A',1,1,[1,1]+Y))

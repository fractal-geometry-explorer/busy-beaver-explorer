"""The shapes of events reached from the first event (step 1096 from blank tape), by a search over the event map of
evmap.py: a parameter of a shape is a constant or "at least L"; a shape is widened until every case of every shape
lands in a shape of the list.  Gives the 13 shapes of the Lean map."""
import os, sys
_HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(_HERE, "..", "..", "..", "..", "tools", "py"))
sys.path.insert(0, _HERE)
from evmap import *

def minval(e):
    if any(a<0 for a in e.c.values()): return None
    return e.k
LET='npabcdeghijkmqrstuvw'
# abstract param: ('C',v) or ('G',L)
def join(x,y):
    if x==y: return x
    lx = x[1]; ly=y[1]
    return ('G',min(lx,ly))
def absof(e):
    if e.is_const(): return ('C',e.k)
    return ('G',minval(e))
def run_key(key, A):
    k=nparams(key); names=list(LET[:k])
    params=[(Lin(a[1]) if a[0]=='C' else Lin(x)+a[1]) for x,a in zip(names,A)]
    items=key_items(key,params)
    out=[]
    for conds,r,oi,c in event_leaves(items):
        if r!='ok':
            out.append((names,conds,(),r,None,None,c.steps)); continue
        f=oi[0][1]
        if not (oi[0][0]=='r' and f.is_const() and f.k in (3,4)):
            out.append((names,conds,(),'BADF',oi,None,c.steps)); continue
        for conds2,res,log in consume_all(f.k,[],oi[1:]):
            if res[0]=='HALT': out.append((names,conds,conds2,'HALT',oi,log,c.steps)); continue
            _,f2,P2,Z2=res
            try: k2,p2=evkey(f2,P2,Z2)
            except Exception as e:
                out.append((names,conds,conds2,'KEYFAIL '+str(e),oi,log,c.steps)); continue
            out.append((names,conds,conds2,('EV',k2,p2),oi,log,c.steps))
    return out
def shapes(verbose=False):
    start=(3,(2,3,2,3),("0","3^","4","3^","1"))
    A={start:[('C',3),('C',6),('C',1),('C',2),('C',0),('C',1)]}
    q=[start]; trans={}; it=0
    while q:
        key=q.pop(0); it+=1
        res=run_key(key,A[key]); trans[key]=(list(A[key]),res)
        nb=sum(1 for *_,r,oi,log,st in res if not isinstance(r,tuple) and r!='HALT')
        (print if verbose else (lambda *a, **k: None))('KEY',key,A[key],'leaves',len(res),'bad',nb,flush=True)
        for names,conds,conds2,r,oi,log,st in res:
            if isinstance(r,tuple):
                k2,p2=r[1],r[2]
                ab=[absof(e) for e in p2]
                if any(a[1] is None for a in ab): (print if verbose else (lambda *a, **k: None))('  NEG',k2,p2); continue
                if k2 not in A: A[k2]=ab; q.append(k2); (print if verbose else (lambda *a, **k: None))('  new',k2,ab)
                else:
                    nw=[join(x,y) for x,y in zip(A[k2],ab)]
                    if nw!=A[k2]:
                        (print if verbose else (lambda *a, **k: None))('  widen',k2,A[k2],'->',nw); A[k2]=nw
                        if k2 not in q: q.append(k2)
            elif r!='HALT': (print if verbose else (lambda *a, **k: None))('  BAD',' '.join(conds+conds2),r)
        if it>200: (print if verbose else (lambda *a, **k: None))('TOO MANY'); break

    return trans, A

if __name__ == "__main__":
    trans, A = shapes(verbose=True)
    print(len(A), "shapes", sum(len(v[1]) for v in trans.values()), "cases")

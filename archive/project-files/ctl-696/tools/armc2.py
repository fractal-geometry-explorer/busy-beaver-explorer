import sys
from armc import *
def reverse(d):
    n=d.n()
    rev={}
    for q in range(n):
        for c in range(NA):
            r=d.t[q][c]
            if r>=0: rev.setdefault((r,c),set()).add(q)
    start=frozenset(d.acc)
    D=determinize(start, lambda S,c: frozenset().union(*[rev.get((q,c),set()) for q in S]) if S else frozenset(), lambda S: 0 in S)
    return minimize(D)
def run2(k,mode,maxit=3000):
    d=start_dfa()
    for it in range(maxit):
        e=post_union(d)
        if mode=='rev': e=reverse(alpha(reverse(e),k))
        elif mode=='both': e=reverse(alpha(reverse(alpha(e,k)),k))
        else: e=alpha(e,k)
        if halts(e):
            print("k=%d %s it=%d HALT size %d"%(k,mode,it,e.n()),flush=True); return None
        if same(e,d):
            print("k=%d %s FIXPOINT it=%d size %d"%(k,mode,it,d.n()),flush=True); return d
        d=e
        if it%50==0: print(" it",it,"size",d.n(),flush=True)
if __name__=="__main__":
    mode=sys.argv[1]
    for k in range(int(sys.argv[2]),int(sys.argv[3])+1):
        r=run2(k,mode)
        if r:
            import pickle; pickle.dump((r.t,r.acc),open('cert_%s_k%d.pkl'%(mode,k),'wb')); break

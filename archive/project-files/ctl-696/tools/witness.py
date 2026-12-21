import sys
from armc import *
from collections import deque
def shortest_with(d, sym):
    # BFS states from start storing path; find q with t[q][sym]>=0 then shortest to accept
    n=d.n()
    def bfs(srcs):
        prev={s:None for s in srcs}; dq=deque(srcs)
        while dq:
            q=dq.popleft()
            for c in range(NA):
                r=d.t[q][c]
                if r>=0 and r not in prev: prev[r]=(q,c); dq.append(r)
        return prev
    p1=bfs([0])
    best=None
    for q in p1:
        if d.t[q][sym]>=0:
            # path to q
            w=[];x=q
            while p1[x] is not None: x,c=p1[x]; w.append(c)
            w=w[::-1]
            r=d.t[q][sym]
            p2=bfs([r]); 
            for a in d.acc:
                if a in p2:
                    w2=[];x=a
                    while p2[x] is not None: x,c=p2[x]; w2.append(c)
                    cand=w+[sym]+w2[::-1]
                    if best is None or len(cand)<len(best): best=cand
    return best
def fmt(w): return ''.join(str(c) if c<2 else "["+"ABCDEF"[(c-2)//2]+str((c-2)%2)+"]" for c in w)
def run_trace(k,mode):
    from armc2 import reverse
    d=start_dfa(); hist=[d]
    for it in range(3000):
        e=post_union(d)
        if mode=='rev': e=reverse(alpha(reverse(e),k))
        elif mode=='fwd': e=alpha(e,k)
        if halts(e):
            w=shortest_with(e,H(5,0)); print("halt witness:",fmt(w)); 
            # back-trace: for previous L's show shortest words
            return e,hist
        d=e; hist.append(d)
k=int(sys.argv[1]); mode=sys.argv[2]
e,hist=run_trace(k,mode)

# python3 signals.py d m > automaton
# Signals (state in which the head leaves over a cut to the right, state in which it comes back) that a right part can send when its first d cells
# are arbitrary and anything may happen beyond; then the coarser rule that only checks every m consecutive signals.
# A 0 read in D inside the right part is dropped: LeftEnd.lean excludes it. States of 1RB1RF_1RC1LC_1LD0LE_---1LE_1RF0LB_0RA1RE.
import sys
T={'A':('1RB','1RF'),'B':('1RC','1LC'),'C':('1LD','0LE'),'D':(None,'1LE'),'E':('1RF','0LB'),'F':('0RA','1RE')}
Q='ABCDEF'
def minimize(delta,start):  # partial DFA, all states accepting
    states=list(range(len(delta)));cls=[0]*len(delta)
    while True:
        sig={};new=[]
        for q in states:
            k=(cls[q],tuple(sorted((a,cls[t]) for a,t in delta[q].items())))
            new.append(sig.setdefault(k,len(sig)))
        if len(sig)==len(set(cls)): break
        cls=new
    # canonical by bfs
    rep={}
    for q in states: rep.setdefault(cls[q],q)
    order={cls[start]:0};q=[cls[start]];out=[]
    for c in q:
        d={}
        for a,t in sorted(delta[rep[c]].items()):
            if cls[t] not in order: order[cls[t]]=len(order);q.append(cls[t])
            d[a]=order[cls[t]]
        out.append(d)
    return out
def step(A):
    # set-state: frozenset of (cell,a)
    def enter(S,s):
        res={};seen=set();st=[(c,a,s) for c,a in S]
        while st:
            x=st.pop()
            if x in seen: continue
            seen.add(x);c,a,q=x
            t=T[q][c]
            if t is None: continue
            w=int(t[0]);n=t[2]
            if t[1]=='L': res.setdefault(n,set()).add((w,a))
            else:
                for (o,i),b in A[a].items():
                    if o==n: st.append((w,b,i))
        return res
    s0=frozenset([(0,0),(1,0)]);idx={s0:0};q=[s0];delta=[]
    for S in q:
        d={}
        for s in Q:
            for n,R in enter(S,s).items():
                R=frozenset(R)
                if R not in idx: idx[R]=len(idx);q.append(R)
                d[(s,n)]=idx[R]
        delta.append(d)
    return minimize(delta,0)
d,m=int(sys.argv[1]),int(sys.argv[2])
A=[{(o,i):0 for o in Q for i in Q}]
for _ in range(d): A=step(A)
print(len(A),'states',file=sys.stderr)
W=set()
for q in range(len(A)):
    cur={((),q)}
    for _ in range(m): cur={(w+(a,),t) for w,r in cur for a,t in A[r].items()}
    W|={w for w,_ in cur}
# nodes: histories up to m-1; prefixes of length<m must start words from A start
idx={():0};q=[((),frozenset([0]))];E=[];seen={}
nodes={}
# start part: exact from A_d start for first m-1 signals, then testable
from collections import deque
st=deque([((),0,0)]);ids={('s',0):0};out=[];key=lambda h,a,l:('s',a,h) if l<m-1 else ('t',h)
ids={key((),0,0):0};dq=deque([((),0,0)])
suc={}
for w in W: suc.setdefault(w[:-1],[]).append(w[-1])
while dq:
    h,a,l=dq.popleft();me=ids[key(h,a,l)]
    if l<m-1:
        for s,t in A[a].items():
            n=(h+(s,),t,l+1);k=key(*n)
            if k not in ids: ids[k]=len(ids);dq.append(n)
            out.append((me,s,ids[k]))
    else:
        for s in suc.get(h,[]):
            n=((h+(s,))[-(m-1):] if m>1 else (),0,l);k=key(*n)
            if k not in ids: ids[k]=len(ids);dq.append(n)
            out.append((me,s,ids[k]))
print(len(ids))
for a,s,b in out: print(a,'ABCDEF'.index(s[0]),'ABCDEF'.index(s[1]),b)

# Product-of-regular-languages invariant search for the bit-stack system of
# 1RB1LE_0RC0RB_1RD1RF_1LA0LE_0LD0LB_---0RD.  Languages are padded (closed under trailing 0s).
import sys
class DFA:
    def __init__(s,t,f,start=0): s.t=t; s.f=f; s.start=start   # t: list of (n0,n1), f: set
def minimize(d):
    # reachable
    seen={d.start};st=[d.start]
    while st:
        q=st.pop()
        for r in d.t[q]:
            if r not in seen: seen.add(r);st.append(r)
    Q=sorted(seen)
    part={q:(1 if q in d.f else 0) for q in Q}
    while True:
        sig={q:(part[q],part[d.t[q][0]],part[d.t[q][1]]) for q in Q}
        ids={};np={}
        for q in Q: np[q]=ids.setdefault(sig[q],len(ids))
        if len(ids)==len(set(part.values())): part=np;break
        part=np
    n=len(set(part.values())); t=[None]*n; f=set()
    for q in Q:
        t[part[q]]=(part[d.t[q][0]],part[d.t[q][1]])
        if q in d.f: f.add(part[q])
    return DFA(t,f,part[d.start])
def empty(d): return len(minimize(d).f)==0
def quot(d,w):
    q=d.start
    for c in w: q=d.t[q][int(c)]
    return minimize(DFA(d.t,d.f,q))
def prepend(d,w):
    # new states: chain for w, dead state
    n=len(d.t); t=list(d.t); dead=n+len(w); f=set(d.f)
    chain=[n+i for i in range(len(w))]
    for i,c in enumerate(w):
        nxt=chain[i+1] if i+1<len(w) else d.start
        e=[dead,dead]; e[int(c)]=nxt; t.append(tuple(e))
    t.append((dead,dead))
    return minimize(DFA(t,f,chain[0] if w else d.start))
def union(a,b):
    idx={};t=[];f=set();st=[(a.start,b.start)];idx[st[0]]=0;t.append(None)
    while st:
        p=st.pop();i=idx[p];e=[]
        for c in (0,1):
            r=(a.t[p[0]][c],b.t[p[1]][c])
            if r not in idx: idx[r]=len(t);t.append(None);st.append(r)
            e.append(idx[r])
        t[i]=tuple(e)
        if p[0] in a.f or p[1] in b.f: f.add(i)
    return minimize(DFA(t,f,0))
def same(a,b):
    st=[(a.start,b.start)];seen=set(st)
    while st:
        p=st.pop()
        if (p[0] in a.f)!=(p[1] in b.f): return False
        for c in (0,1):
            r=(a.t[p[0]][c],b.t[p[1]][c])
            if r not in seen: seen.add(r);st.append(r)
    return True
def zeros(): return DFA([(0,1),(1,1)],{0},0)   # 0*
def sample(d,maxlen=40):
    from collections import deque
    dq=deque([(d.start,'')]);seen={d.start}
    while dq:
        q,w=dq.popleft()
        if q in d.f: return w or 'eps'
        for c in (0,1):
            r=d.t[q][c]
            if r not in seen: seen.add(r);dq.append((r,w+str(c)))
    return None
# rules: (d, pL, pR, d2, qL, qR)
X='x'
RULES=[('>','','1','>','0',''),
 ('>','','000','<','','011'),('>','','001','<','','011'),
 ('>','','0110','>','0110',''),('>','','0111','<','','0000'),
 ('<','00','','>','01',''),('<','010','','<','','011'),('<','0110','','<','','0111'),
 ('<','0111','0','>','1100','1'),('<','0111','1','<','100','00'),
 ('<','10','','<','','00'),('<','110','','<','','011'),
 ('<','111','0','<','0','011'),('<','111','1','<','0','011')]
def run(maxit=200,verbose=True):
    A={'>':prepend(zeros(),'1'),'<':DFA([(0,0)],set())}
    B={'>':zeros(),'<':DFA([(0,0)],set())}
    for it in range(maxit):
        nA=dict(A);nB=dict(B)
        bad=quot(B['>'],'010')
        if not empty(bad): return ('HALT-REACHABLE(abstract)',it,sample(bad),{k:len(v.t) for k,v in A.items()},{k:len(v.t) for k,v in B.items()})
        for d,pL,pR,d2,qL,qR in RULES:
            a=quot(A[d],pL); b=quot(B[d],pR)
            if empty(a) or empty(b): continue
            nA[d2]=union(nA[d2],prepend(a,qL)); nB[d2]=union(nB[d2],prepend(b,qR))
        if all(same(nA[k],A[k]) for k in A) and all(same(nB[k],B[k]) for k in B):
            return ('CLOSED',it,{k:len(v.t) for k,v in A.items()},{k:len(v.t) for k,v in B.items()})
        A,B=nA,nB
        if verbose: print(it,{k:len(v.t) for k,v in A.items()},{k:len(v.t) for k,v in B.items()},flush=True)
    return ('NOFIX',)
if __name__=='__main__': print(run(int(sys.argv[1]) if len(sys.argv)>1 else 200))

"""Tiny regex -> NFA -> DFA over {0,1}. Regex: 0 1 ( ) | * + ? and spaces ignored; '.' = any cell."""
import itertools
class NFA:
    def __init__(self): self.n=0; self.eps={}; self.tr={}
    def new(self):
        q=self.n; self.n+=1; self.eps[q]=set(); self.tr[q]={0:set(),1:set()}; return q
def parse(rx, A):
    s=rx.replace(' ',''); pos=[0]
    def peek(): return s[pos[0]] if pos[0]<len(s) else None
    def eat(): c=s[pos[0]]; pos[0]+=1; return c
    def alt():
        a,b=cat()
        while peek()=='|':
            eat(); c,d=cat(); i=A.new(); o=A.new(); A.eps[i]|={a,c}; A.eps[b].add(o); A.eps[d].add(o); a,b=i,o
        return a,b
    def cat():
        i=A.new(); cur=i
        while peek() not in (None,'|',')'):
            a,b=post(); A.eps[cur].add(a); cur=b
        return i,cur
    def post():
        a,b=atom()
        while peek() in ('*','+','?'):
            op=eat(); i=A.new(); o=A.new(); A.eps[i].add(a); A.eps[b].add(o)
            if op in '*?': A.eps[i].add(o)
            if op in '*+': A.eps[b].add(a)
            a,b=i,o
        return a,b
    def atom():
        c=eat()
        if c=='(':
            r=alt(); assert eat()==')'; return r
        i=A.new(); o=A.new()
        if c=='.': A.tr[i][0].add(o); A.tr[i][1].add(o)
        else: A.tr[i][int(c)].add(o)
        return i,o
    r=alt(); assert pos[0]==len(s), s[pos[0]:]; return r
def closure(A,S):
    S=set(S); st=list(S)
    while st:
        q=st.pop()
        for p in A.eps[q]:
            if p not in S: S.add(p); st.append(p)
    return frozenset(S)
def reverse_dfa(rx):
    A=NFA(); i,o=parse(rx,A)
    return reverse_dfa_nfa(A,i,o)
def reverse_dfa_nfa(A,i,o):
    """DFA reading words of L backwards (last letter first). states: ints, 0 = initial; dead = -1."""
    # reverse
    R={q:{0:set(),1:set()} for q in range(A.n)}; Reps={q:set() for q in range(A.n)}
    for q in range(A.n):
        for p in A.eps[q]: Reps[p].add(q)
        for x in (0,1):
            for p in A.tr[q][x]: R[p][x].add(q)
    B=NFA(); B.n=A.n; B.eps=Reps; B.tr=R
    start=closure(B,{o}); idx={start:0}; todo=[start]; delta={}; acc=set()
    while todo:
        S=todo.pop(); q=idx[S]
        if i in S: acc.add(q)
        for x in (0,1):
            T=closure(B,{p for s in S for p in B.tr[s][x]})
            if not T: delta[(q,x)]=-1; continue
            if T not in idx: idx[T]=len(idx); todo.append(T)
            delta[(q,x)]=idx[T]
    return minimize(len(idx),delta,acc)
def minimize(n,delta,acc):
    # Moore; states 0..n-1, -1 dead (kept as sink)
    part={q:(q in acc) for q in range(n)}
    while True:
        sig={q:(part[q],)+tuple(part.get(delta[(q,x)],'D') for x in (0,1)) for q in range(n)}
        ids={}; newp={}
        for q in range(n): newp[q]=ids.setdefault(sig[q],len(ids))
        if len(ids)==len(set(part.values())): break
        part=newp
    # renumber with initial 0
    order={}; 
    for q in [0]+list(range(n)):
        order.setdefault(newp[q],len(order))
    d2={}; a2=set()
    for q in range(n):
        for x in (0,1):
            t=delta[(q,x)]; d2[(order[newp[q]],x)]=-1 if t==-1 else order[newp[t]]
        if q in acc: a2.add(order[newp[q]])
    return len(order),d2,a2
def run_in(dfa, cells_outward):
    """state of the rest (cells outward from the head), reading inward from the far end."""
    n,d,acc=dfa; q=0
    for c in reversed(cells_outward):
        q=d[(q,c)]
        if q==-1: return -1
    return q

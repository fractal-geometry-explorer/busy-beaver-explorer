# Regular language over bits given by a token regex; reverse-reading DFA with the fix.py interface.
from collections import defaultdict
MWIN=8
TB={'D':'1100','o':'0110','i':'0010','Z':'0','1':'1','0':'0','a':'0001','c':'0011'}
class NFA:
    def __init__(s): s.n=0; s.eps=defaultdict(set); s.ed=defaultdict(set)
    def new(s): s.n+=1; return s.n-1
def parse(rx, nfa):
    pos=[0]
    def atom():
        c=rx[pos[0]]
        if c=='(':
            pos[0]+=1; f=alt(); assert rx[pos[0]]==')'; pos[0]+=1; return f
        if c=='<':
            j=rx.index('>',pos[0]); bits=rx[pos[0]+1:j]; pos[0]=j+1
        else: bits=TB[c]; pos[0]+=1
        a=nfa.new(); cur=a
        for b in bits:
            nx=nfa.new(); nfa.ed[(cur,int(b))].add(nx); cur=nx
        return (a,cur)
    def post():
        a,b=atom()
        while pos[0]<len(rx) and rx[pos[0]] in '+*?':
            op=rx[pos[0]]; pos[0]+=1
            s,e=nfa.new(),nfa.new()
            nfa.eps[s].add(a); nfa.eps[b].add(e)
            if op in '+*': nfa.eps[b].add(a)
            if op in '*?': nfa.eps[s].add(e)
            a,b=s,e
        return a,b
    def seq():
        s=nfa.new(); cur=s
        while pos[0]<len(rx) and rx[pos[0]] not in '|)':
            a,b=post(); nfa.eps[cur].add(a); cur=b
        return s,cur
    def alt():
        s,e=nfa.new(),nfa.new()
        while True:
            a,b=seq(); nfa.eps[s].add(a); nfa.eps[b].add(e)
            if pos[0]<len(rx) and rx[pos[0]]=='|': pos[0]+=1; continue
            return s,e
    r=alt(); assert pos[0]==len(rx),(rx,pos); return r
class RLang:
    def __init__(s, rx):
        nfa=NFA(); st,en=parse(rx,nfa)
        # reversed NFA
        s.reps=defaultdict(set); s.red=defaultdict(set)
        for u,vs in nfa.eps.items():
            for v in vs: s.reps[v].add(u)
        for (u,b),vs in nfa.ed.items():
            for v in vs: s.red[(v,b)].add(u)
        s.acc=st
        s.memo={}
        S0=s.close({en})
        while True:
            S1=S0|s.step0(S0,0)
            if S1==S0: break
            S0=S1
        s.memo={}; s.start=(S0,'')
    def close(s,S):
        S=set(S); todo=list(S)
        while todo:
            u=todo.pop()
            for v in s.reps.get(u,()):
                if v not in S: S.add(v); todo.append(v)
        return frozenset(S)
    def step0(s,q,b):
        key=(q,b)
        if key not in s.memo:
            out=set()
            for u in q: out|=s.red.get((u,b),set())
            s.memo[key]=s.close(out) if out else frozenset()
        return s.memo[key]
    def step(s,qq,b):
        if qq==s.start and b==0: return qq
        q,win=qq; sub=s.step0(q,b)
        if not sub: return None
        return (sub,(str(b)+win)[:MWIN])
    def pre(s,q,w):
        if q==s.start: w=w.rstrip('0')
        for c in reversed(w):
            if q is None: return None
            q=s.step(q,int(c))
        return q
    def boundary(s,q): return q is not None and s.acc in q[0]
    def member(s,w): return s.boundary(s.pre(s.start,w))

class FLang(RLang):
    """L = (f_1 | ... | f_n) . body ; remembers which fronts a word can be parsed with."""
    def __init__(s, fronts, body):
        s.fronts=list(fronts)
        nfa=NFA(); st=nfa.new(); s.fs=[]
        mid=nfa.new()
        for f in s.fronts:
            a,b=parse(f if f else '<>',nfa); nfa.eps[st].add(a); nfa.eps[b].add(mid); s.fs.append(a)
        a,b=parse(body,nfa); nfa.eps[mid].add(a); en=b
        s.reps=defaultdict(set); s.red=defaultdict(set)
        for u,vs in nfa.eps.items():
            for v in vs: s.reps[v].add(u)
        for (u,bb),vs in nfa.ed.items():
            for v in vs: s.red[(v,bb)].add(u)
        s.acc=st; s.memo={}
        S0=s.close({en})
        while True:
            S1=S0|s.step0(S0,0)
            if S1==S0: break
            S0=S1
        s.memo={}; s.start=(S0,'')
    def initpred(s,r,i): return r is not None and s.fs[i] in r[0]
    def which(s,q): return [s.fronts[i] for i,a in enumerate(s.fs) if q and a in q[0]]

class SufLang(RLang):
    """L = A | suffixes(B): A, B regexes over tokens."""
    def __init__(s, rxA, rxB):
        nfa=NFA(); st=nfa.new(); en=nfa.new()
        a,b=parse(rxA,nfa); nfa.eps[st].add(a); nfa.eps[b].add(en)
        n0=nfa.n
        a2,b2=parse(rxB,nfa); n1=nfa.n
        for u in range(n0,n1): nfa.eps[st].add(u)
        nfa.eps[b2].add(en)
        s.reps=defaultdict(set); s.red=defaultdict(set)
        for u,vs in nfa.eps.items():
            for v in vs: s.reps[v].add(u)
        for (u,bb),vs in nfa.ed.items():
            for v in vs: s.red[(v,bb)].add(u)
        s.acc=st; s.memo={}
        S0=s.close({en})
        while True:
            S1=S0|s.step0(S0,0)
            if S1==S0: break
            S0=S1
        s.memo={}; s.start=(S0,'')

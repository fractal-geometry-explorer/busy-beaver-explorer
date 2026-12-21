"""Closed tape language with inward DFAs that count 1-runs mod 3.
Each side is abstracted by the state of a DFA reading that side from the far (blank) end toward the head.
pop (head reads/moves onto a cell of a side) = DFA predecessors; push = DFA step."""
import sys
from collections import deque
M='1RB1LE_1RC1LF_0RD1RD_1LE0RE_0LA0LB_---1LE'
def parse(m):
    T=[]
    for s in m.split('_'):
        row=[]
        for j in (0,3):
            t=s[j:j+3]
            row.append(None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65))
        T.append(row)
    return T
class DFA:
    def __init__(self, step, init):
        # explore states reachable from init
        self.init=init; self.step=step; self.states=[init]; idx={init:0}; q=[init]; self.delta={}
        while q:
            a=q.pop()
            for x in (0,1):
                b=step(a,x)
                if b is None: continue
                if b not in idx: idx[b]=len(self.states); self.states.append(b); q.append(b)
                self.delta[(a,x)]=b
        self.pred={}
        for (a,x),b in self.delta.items(): self.pred.setdefault(b,[]).append((x,a))
    def pops(self,q): return self.pred.get(q,[])   # (x, state of the rest)
def run(dl, dr, T, limit=10**7, verbose=True):
    start=(0,dl.init,dr.init); seen={start:None}; todo=deque([start]); halts=[]
    while todo:
        c=todo.popleft(); s,ql,qr=c
        for x,qr2 in dr.pops(qr):
            t=T[s][x]
            if t is None: halts.append((c,x)); continue
            w,d,s2=t
            outs=[]
            if d==1:
                p=dl.delta.get((ql,w))
                if p is None: halts.append(('Lbad',c,x)); continue
                outs.append((s2,p,qr2))
            else:
                p1=dr.delta.get((qr2,w))
                if p1 is None: halts.append(('Rbad',c,x)); continue
                for y,ql2 in dl.pops(ql):
                    p0=dr.delta.get((p1,y))
                    if p0 is None: halts.append(('Rbad2',c,x,y)); continue
                    outs.append((s2,ql2,p0))
            for n in outs:
                if n not in seen:
                    seen[n]=(c,x); todo.append(n)
                    if len(seen)>limit: return seen,halts,'LIMIT'
    return seen,halts,'DONE'
def absside(d, cells):
    """cells listed outward from the head; DFA reads inward (far end first)."""
    q=d.init
    for x in reversed(cells):
        q=d.delta.get((q,x))
        if q is None: return None
    return q
def concrete(n):
    T=parse(M); tape={}; h=0; s=0
    for _ in range(n):
        x=tape.get(h,0); w,d,s2=T[s][x]; tape[h]=w; h+=d; s=s2
    lo=min(list(tape)+[h]); hi=max(list(tape)+[h])
    left=[tape.get(p,0) for p in range(h-1,lo-1,-1)]
    right=[tape.get(p,0) for p in range(h,hi+1)]
    return s,left,right
def run_from(dl,dr,T,starts,limit=10**7):
    seen={st:None for st in starts}; todo=deque(starts); halts=[]
    while todo:
        c=todo.popleft(); s,ql,qr=c
        for x,qr2 in dr.pops(qr):
            t=T[s][x]
            if t is None: halts.append((c,x)); continue
            w,d,s2=t
            outs=[]
            if d==1:
                p=dl.delta.get((ql,w))
                if p is None: halts.append(('Lbad',c,x)); continue
                outs.append((s2,p,qr2))
            else:
                p1=dr.delta.get((qr2,w))
                if p1 is None: halts.append(('Rbad',c,x)); continue
                for y,ql2 in dl.pops(ql):
                    p0=dr.delta.get((p1,y))
                    if p0 is None: halts.append(('Rbad2',c,x,y)); continue
                    outs.append((s2,ql2,p0))
            for n in outs:
                if n not in seen:
                    seen[n]=(c,x); todo.append(n)
                    if len(seen)>limit: return seen,halts,'LIMIT'
    return seen,halts,'DONE'

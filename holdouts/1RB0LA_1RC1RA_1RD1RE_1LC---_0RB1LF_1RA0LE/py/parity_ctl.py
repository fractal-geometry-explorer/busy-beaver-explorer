"""Closed tape languages for 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE built from a hand grammar times a window.

The abstraction is the one of tools/lean/TM/CTL.lean: (state, left automaton state, right automaton state), automata
read outward from the head.  Here each automaton is given as a DFA reading inward (from the far end toward the head),
so pushing a cell is deterministic; its outward edges are the reversed inward ones.  `explore` computes the least set
closed under the machine's steps from blank tape and records every halting step and every escape (a step whose result
no automaton state accepts).  `windowed`, `windowed2`, `windowed3` build the product of a grammar with an exact window
of the W nearest cells (exempt, checked, or with only the head cell relaxed by a set H).  A run with no failure would be
a certificate for `bbtools.ctl.check` and `TM.CTL.not_halts`; none was found (README, "The parity law").

usage: python3 parity_ctl.py WL WR     (refined grammar of the README, head cell relaxed)
"""
# forward closure of the CTL abstraction of TM/CTL.lean, with outward NFAs given as inward DFAs
M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE"
delta={}
for i,p in enumerate(M.split('_')):
    for r in range(2):
        x=p[3*r:3*r+3]
        delta[(i,r)] = None if x[2]=='-' else (int(x[0]), 'R' if x[1]=='R' else 'L', ord(x[2])-65)

class Auto:
    def __init__(self, inward, acc):
        # inward: dict (p,x)->p'. outward edges (p',x,p)
        self.edges=[(q2,x,p) for (p,x),q2 in inward.items()]
        self.acc=list(acc)
        self.states=sorted({e[0] for e in self.edges}|{e[2] for e in self.edges}|set(acc))
    def pops(self,q):
        r=[(x,p) for (a,x,p) in self.edges if a==q]
        if q in self.acc: r.append((0,q))
        return r
    def preds(self,ql,w):  # states q with edge (q,w,ql)
        return [a for (a,x,p) in self.edges if x==w and p==ql]

def explore(AL,AR,start=0,limit=10**6,trace=False):
    S0=(start,AL.acc[0],AR.acc[0])
    S={S0:None}; work=[S0]; halts=[]
    while work:
        a=work.pop()
        st,ql,qr=a
        for (x,qr2) in AR.pops(qr):
            d=delta[(st,x)]
            if d is None: halts.append((a,x)); continue
            w,dr,s2=d
            news=[]
            if dr=='R':
                for q in AL.preds(ql,w): news.append((s2,q,qr2))
            else:
                for (y,ql2) in AL.pops(ql):
                    got=[(s2,ql2,p0) for q1 in AR.preds(qr2,w) for p0 in AR.preds(q1,y)]
                    if not got: halts.append((a,('escL',x,y,ql2)))
                    news+=got
            if not news: halts.append((a,('esc',x)))
            for n in news:
                if n not in S:
                    S[n]=(a,x); work.append(n)
        if len(S)>limit: break
    return S,halts

def path(S,a):
    out=[]
    while a is not None:
        out.append(a); p=S[a]; a=p[0] if p else None
    return out[::-1]

def windowed(G, W, start=0):
    # inward DFA product with exact window of W nearest cells
    s0=(start,(0,)*W); idx={s0:0}; st=[s0]; inward={}
    i=0
    while i<len(st):
        g,win=st[i]
        for x in (0,1):
            if W==0 or (g,win[0]) in G:
                if W==0:
                    if (g,x) not in G: continue
                    n=(G[(g,x)],())
                else:
                    n=(G[(g,win[0])], win[1:]+(x,))
                if n not in idx: idx[n]=len(st); st.append(n)
                inward[(i,x)]=idx[n]
        i+=1
    return Auto(inward,[0]), st

def windowed2(G, W, e, start=0):
    # state (g, last W cells); g = G-state of everything but the e nearest cells (e <= W)
    assert e<=W
    s0=(start,(0,)*W); idx={s0:0}; st=[s0]; inward={}
    i=0
    while i<len(st):
        g,win=st[i]
        for x in (0,1):
            feed = x if e==0 else win[-e]
            if (g,feed) not in G: continue
            n=(G[(g,feed)], (win+(x,))[len(win)+1-W:] if W>0 else ())
            if n not in idx: idx[n]=len(st); st.append(n)
            inward[(i,x)]=idx[n]
        i+=1
    return Auto(inward,[0]), st

def windowed3(G, H, W, start=0):
    # e=1 with a relaxed check of the nearest cell: (g, nearest) must be in G or H
    s0=(start,(0,)*W); idx={s0:0}; st=[s0]; inward={}
    i=0
    while i<len(st):
        g,win=st[i]
        for x in (0,1):
            feed = win[-1]
            if (g,feed) not in G: continue
            g2=G[(g,feed)]
            if (g2,x) not in G and (g2,x) not in H: continue
            n=(g2, (win+(x,))[1:])
            if n not in idx: idx[n]=len(st); st.append(n)
            inward[(i,x)]=idx[n]
        i+=1
    return Auto(inward,[0]), st

if __name__ == "__main__":
    import sys
    R={(0,0):0,(0,1):1,(1,1):3,(1,0):4,(2,0):4,(3,0):7,(4,1):1,(4,0):5,(5,1):2,(5,0):6,(6,0):5,(7,1):8,(8,0):4}
    H={(6,1),(2,1),(3,1),(8,1)}
    L={(0,0):0,(0,1):1,(1,1):2,(2,1):1,(2,0):3,(3,1):1}
    WL,WR=int(sys.argv[1]),int(sys.argv[2])
    AL,_=windowed2(L,WL,0); AR,_=windowed3(R,H,WR)
    S,h=explore(AL,AR)
    print("abstract configurations",len(S),"failures",len(h))

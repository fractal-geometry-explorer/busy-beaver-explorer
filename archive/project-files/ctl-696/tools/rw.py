# generic one-rewrite image of a DFA language under 2-letter rules (a,b)->(c,d)
from armc import *
def rules_post():
    R=[]
    for (s,x),(w,d,s2) in tr.items():
        for y in (0,1):
            if d=='R': R.append(((H(s,x),y),(w,H(s2,y))))
            else: R.append(((y,H(s,x)),(H(s2,y),w)))
    return R
def rules_pre():
    return [(b,a) for (a,b) in rules_post()]
def image_union(d, rules):
    T=d.t
    # NFA reading NEW word: ('M',q) copy of original; ('0',q) before rewrite; ('P',q,c2) after reading new c1 expecting c2 ; ('1',q) after
    byfirst={}
    for (a,b),(c1,c2) in rules: byfirst.setdefault(c1,[]).append((a,b,c2))
    def step(S,c):
        out=set()
        for st in S:
            tag=st[0]
            if tag=='M':
                r=T[st[1]][c]
                if r>=0: out.add(('M',r))
            elif tag=='1':
                r=T[st[1]][c]
                if r>=0: out.add(('1',r))
            elif tag=='0':
                q=st[1]
                r=T[q][c]
                if r>=0: out.add(('0',r))
                for (a,b,c2) in byfirst.get(c,()):
                    q1=T[q][a]
                    if q1>=0:
                        q2=T[q1][b]
                        if q2>=0: out.add(('P',q2,c2))
            elif tag=='P':
                if c==st[2]: out.add(('1',st[1]))
        return frozenset(out)
    acc=d.acc
    D=determinize(frozenset([('M',0),('0',0)]), step, lambda S: any((st[0] in 'M1') and st[1] in acc for st in S))
    return minimize(D)
def onehead_filter(d):
    # intersect with 0/1* head 0/1*
    t=[[-1]*NA for _ in range(2)]
    for c in (0,1): t[0][c]=0; t[1][c]=1
    for h in range(2,NA): t[0][h]=1
    return intersect(d,DFA(t,{1}))
def intersect(a,b):
    idx={(0,0):0}; order=[(0,0)]; trans=[]; acc=set(); i=0
    while i<len(order):
        p,q=order[i]; row=[-1]*NA
        for c in range(NA):
            r1=a.t[p][c]; r2=b.t[q][c]
            if r1>=0 and r2>=0:
                k=(r1,r2)
                if k not in idx: idx[k]=len(order); order.append(k)
                row[c]=idx[k]
        trans.append(row)
        if p in a.acc and q in b.acc: acc.add(i)
        i+=1
    return minimize(DFA(trans,acc))
def bad0():
    # Sigma01* (F,0) Sigma01*  -- any config with F reading 0 (pad both)
    t=[[-1]*NA,[-1]*NA]
    t[0][0]=0;t[0][1]=0;t[0][H(5,0)]=1;t[1][0]=1;t[1][1]=1
    return DFA(t,{1})
def contains_start(d):
    s=start_dfa(); return intersect(d,s).acc!=set() and len(intersect(d,s).acc)>0

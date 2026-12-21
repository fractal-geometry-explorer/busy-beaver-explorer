import sys
from collections import defaultdict
from fix import RULES, BAD
def run_top(L, s4, maxstates=400000, inits=None):
    # all DFA states reachable from start (reverse reading), restricted to boundary at the end
    states={L.start}; todo=[L.start]; rep={L.start:''}
    from collections import deque
    todo=deque([L.start])
    while todo:
        q=todo.popleft()
        for b in (0,1):
            r=L.step(q,b)
            if r and r not in states:
                states.add(r); todo.append(r); rep[r]=str(b)+rep[q]
                if len(states)>maxstates: raise Exception('too many states')
    # state of a word = boundary-restricted subset; a word is in L iff nonempty boundary subset
    # preimage tables
    pre_cache={}
    def preimg(q,w):
        if w not in pre_cache:
            d=defaultdict(list)
            for r in states: d[L.pre(r,w)].append(r)
            pre_cache[w]=d
        return pre_cache[w].get(q,[])
    def B(q): return q
    rho=defaultdict(set); A=set(); work=[]; deps=defaultdict(set)
    why={}
    def addA(q,y=None):
        if q not in A: A.add(q); work.append(q); why.setdefault(q,y)
    def use(r,q,y=None):
        addA(r,y); deps[r].add(q); return rho[r]
    L.why=why; L.rep=rep; wit={}
    L.wit=wit
    def W(q):
        r=wit.get(q, rep.get(q))
        return r if r is not None else '?'
    if inits is None:
        top0=B(L.pre(L.start,s4)); addA(top0); tops={top0}
    else:
        tops=set()
        for w0 in inits:
            for r in states:
                if L.pre(r,'')==r and getattr(L,'initpred')(r,w0): addA(r,('init',w0))
    it=0
    while work:
        q=work.pop(); it+=1
        if not L.boundary(q):
            if getattr(L,'ignore_empty',False): continue
            L.A=A; L.rho=rho
            return ('EMPTY', why.get(q), W(q))
        new=set()
        for w in BAD:
            if preimg(q,w): L.A=A; L.rho=rho; return ('BAD',w,q,W(q),[rep[r] for r in preimg(q,w)][:3])
        for w,name in RULES:
            for r in preimg(q,w):
                if name not in ('R1','R2') and not L.boundary(r) and not getattr(L,'ignore_empty',False): return ('EMPTY', ('suffix of',q), rep[r])
                if name=='R1': z=B(L.pre(r,'00')); new.add(z); why.setdefault(z,('R1 res',r,q)); wit.setdefault(z,'00'+W(r))
                elif name=='R2': z=B(L.pre(r,'011')); new.add(z); why.setdefault(z,('R2 res',r,q)); wit.setdefault(z,'011'+W(r))
                else:
                    ts=list(use(r,q,('arg of',name,q)))
                    for t in ts:
                        if name=='R3': z=B(L.pre(t,'0110')); new.add(z); why.setdefault(z,('R3 res',t,q)); wit.setdefault(z,'0110'+W(t))
                        elif name=='R5': z=B(L.pre(t,'01100')); new.add(z); why.setdefault(z,('R5 res',t,q)); wit.setdefault(z,'01100'+W(t))
                        elif name=='R6': z=B(L.pre(t,'0110110')); new.add(z); why.setdefault(z,('R6 res',t,q)); wit.setdefault(z,'0110110'+W(t))
                        elif name=='R4':
                            for u in list(use(t,q,('2nd arg R4',q))): z=B(L.pre(u,'1100')); new.add(z); why.setdefault(z,('R4 res',u,t,q)); wit.setdefault(z,'1100'+W(u))
                        elif name=='R7':
                            a=B(L.pre(t,'110')); why.setdefault(a,('R7 110+res',t,q)); wit.setdefault(a,'110'+W(t))
                            for u in list(use(a,q)): new.add(B(L.pre(u,'1100')))
        if not new<=rho[q]:
            rho[q]|=new
            for p in deps[q]: work.append(p)
        if q in tops:
            def addtop(n,y):
                if n is None: L.badtop=y; return
                if n[1].startswith('00110'): L.badtop=('prefix again',y); 
                wit.setdefault(n,'?')
                if n not in tops: tops.add(n); addA(n,y); 
            for w,name in RULES:
                for r in preimg(q,w):
                    if name=='R1': n=L.pre(r,'000'); wit.setdefault(n,'000'+W(r)); addtop(n,('top R1',r,q))
                    elif name=='R2':
                        n=L.pre(r,'0011')
                        if n is not None and not n[1].startswith('00110'): wit.setdefault(n,'0011'+W(r)); addtop(n,('top R2',r,q))
                        if r[1].startswith('0') or r==L.start:
                            for r2 in preimg(r,'0'): wit.setdefault(r2,W(r2)); addtop(r2,('top R2 strip',r,q))
                            if r==L.start: addtop(L.start,('top R2 blank',q))
                    elif name=='R3':
                        for t in list(use(r,q)): addtop(t,('top R3',t,q))
                    elif name=='R4':
                        for t in list(use(r,q)):
                            for u in list(use(t,q)): n=L.pre(u,'01100'); wit.setdefault(n,'01100'+W(u)); addtop(n,('top R4',u,q))
                    elif name=='R6':
                        for t in list(use(r,q)): n=L.pre(t,'110'); wit.setdefault(n,'110'+W(t)); addtop(n,('top R6',t,q))
                    elif name=='R7':
                        for t in list(use(r,q)):
                            a=L.pre(t,'110')
                            for u in list(use(a,q)): n=L.pre(u,'01100'); wit.setdefault(n,'01100'+W(u)); addtop(n,('top R7',u,q))
                    elif name=='R5': L.badtop=('R5 at top',q)
    L.A=A; L.rho=rho
    return ('CLOSED',len(A),len(states),it)

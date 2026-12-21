"""Abstract interpretation of the overflow cascade.
Objects are nondeterministic transducers: graph[state][call] = frozenset of (answer, next_state); answer 'ERR' = unknown.
Calls are states 'A'..'F' entering the object from its right edge; answer = state on leaving it to the right.
"""
import sys, itertools, collections
T={('A',0):(1,1,'B'),('A',1):(0,-1,'D'),('B',0):(0,-1,'C'),('B',1):(0,1,'E'),('C',0):(1,-1,'A'),('C',1):(0,1,'D'),
   ('D',0):(0,1,'B'),('D',1):(0,-1,'D'),('E',0):(1,1,'C'),('E',1):(1,1,'F'),('F',0):(1,1,'A'),('F',1):None}
PROT={
 'Q0':{0:{'D':[('B',1)]},1:{'C':[('E',0),('B',2)]},2:{'C':[('E',0)]}},
 'Q0d':{0:{'D':[('B',1)]},1:{'C':[('D',0)]}},
 'Q1':{0:{'A':[('B',0),('D',1)]},1:{'D':[('B',2)]},2:{'C':[('D',3)]},3:{'A':[('B',0)]}},
 'Q2':{0:{'A':[('C',0)],'D':[('C',0)]}},
}
CALLS='ABCDEF'
class Obj:
    """explicit graph; states are hashable; start state"""
    def __init__(s,graph,start): s.g=graph; s.start=start
def qchain(q,ph=0):
    g={}
    for p in PROT[q]:
        g[('Q',q,p)]={c:frozenset((a,('Q',q,np_)) for a,np_ in lst) for c,lst in PROT[q][p].items()}
    return Obj(g,('Q',q,ph))
def pending(p,m,K):
    """protocol p for exactly m complete +1s (nondet alternatives), then object K"""
    g=dict(K.g)
    def key(c,ph): return ('N',p,c,ph,id(K))
    for c in range(m):
        for ph in PROT[p]:
            st=key(c,ph); g[st]={}
            for call,lst in PROT[p][ph].items():
                outs=set()
                for a,np_ in lst:
                    if np_==0: nxt = key(c+1,0) if c+1<m else K.start
                    else: nxt=key(c,np_)
                    outs.add((a,nxt))
                g[st][call]=frozenset(outs)
    return Obj(g, key(0,0) if m>0 else K.start)
def compose(cells,B,maxsteps=400):
    """region cells (left->right) in front of object B. Returns Obj for cells+B, exploring from start."""
    g={}; start=(tuple(cells),B.start); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        g[st]={}
        for c in CALLS:
            outs=set()
            # configurations: (cells, bstate, pos, state)
            frontier=[(st[0],st[1],len(st[0])-1,c,0)]
            while frontier:
                cl,bs,pos,q,n=frontier.pop()
                if n>maxsteps: outs.add(('ERR',None)); continue
                if pos<0:
                    tr=B.g.get(bs,{}).get(q)
                    if tr is None: outs.add(('ERR',None)); continue
                    for a,nbs in tr:
                        if a=='ERR': outs.add(('ERR',None)); continue
                        frontier.append((cl,nbs,0,a,n+1))
                    continue
                if pos>=len(cl):
                    outs.add((q,(cl,bs))); continue
                tr=T[(q,cl[pos])]
                if tr is None: outs.add(('HALT',None)); continue
                l=list(cl); l[pos]=tr[0]
                frontier.append((tuple(l),bs,pos+tr[1],tr[2],n+1))
            g[st][c]=frozenset(outs)
            for a,ns in outs:
                if ns is not None and ns not in g: todo.append(ns)
    return Obj(g,start)
def concrete_end(word,depth=6):
    """the far end: word (left->right) with blank beyond; concrete, explored for `depth` calls, then ERR."""
    pad=12
    g={}; start=(word,0); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        w,d=st; g[st]={}
        if d>=depth:
            for c in CALLS: g[st][c]=frozenset([('ERR',None)])
            continue
        for c in CALLS:
            cl=[0]*pad+[int(x) for x in w]; pos=len(cl)-1; q=c; n=0; res=None
            while n<2000:
                if pos<0: cl=[0]*pad+cl; pos+=pad
                if pos>=len(cl): break
                tr=T[(q,cl[pos])]
                if tr is None: res='HALT'; break
                cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
            if res=='HALT': g[st][c]=frozenset([('HALT',None)]); continue
            nw=''.join(map(str,cl)).lstrip('0')
            ns=(nw,d+1); g[st][c]=frozenset([(q,ns)])
            todo.append(ns)
    return Obj(g,start)

REG={'d0':(('1000','1010'),'Q0','Q0'),'M':(('0110',),'Q0','Q1'),'d1':(('0100','0101'),'Q1','Q1'),'X1':(('1',),'Q1','Q2'),
     'd2':(('0001','0101'),'Q2','Q2'),'X2':(('101',),'Q2','Q2'),'P':(('1101',),'Q2','Q0')}
def reachable(O):
    seen=set([O.start]); st=[O.start]
    while st:
        s=st.pop()
        for c,outs in O.g.get(s,{}).items():
            for a,ns in outs:
                if ns is not None and ns not in seen: seen.add(ns); st.append(ns)
    return seen
def collapse(O,may=None):
    """replace states simulated by protocol chains with ('QS', frozenset((q,ph))) abstract states"""
    S=reachable(O)
    R={s:(set((q,ph) for q in PROT for ph in PROT[q]) if (may is None or may(s)) else set()) for s in S}
    changed=True
    while changed:
        changed=False
        for s in S:
            for (q,ph) in list(R[s]):
                ok=True
                for c,lst in PROT[q][ph].items():
                    if c not in O.g[s]: ok=False; break
                    for a,ns in O.g[s][c]:
                        if a=='NEXT': continue
                        if ns is None or not any(aa==a and (q,np_) in R[ns] for aa,np_ in lst): ok=False; break
                    if not ok: break
                if not ok: R[s].discard((q,ph)); changed=True
    global LASTR
    LASTR=R
    # build new graph: states with nonempty R become QS(set), others keep transitions
    def qs_state(sset): return ('QS',frozenset(sset))
    g={}; todo=[]
    def node(s): return qs_state(R[s]) if R[s] else s
    start=node(O.start); todo=[start]
    while todo:
        n=todo.pop()
        if n in g: continue
        g[n]={}
        if isinstance(n,tuple) and n[0]=='QS':
            members=n[1]
            for c in CALLS:
                allowed=None
                for (q,ph) in members:
                    if c in PROT[q][ph]:
                        ans=set((a,(q,np_)) for a,np_ in PROT[q][ph][c])
                        allowed=ans if allowed is None else allowed  # union of members' (sound: intersection of behaviours ⊆ each)
                if allowed is None: continue
                # answers allowed by every member that accepts c
                outs=set()
                answers=None
                for (q,ph) in members:
                    if c in PROT[q][ph]:
                        a_s=set(a for a,_ in PROT[q][ph][c])
                        answers=a_s if answers is None else answers & a_s
                for a in answers:
                    nxt=set()
                    for (q,ph) in members:
                        if c in PROT[q][ph]:
                            for aa,np_ in PROT[q][ph][c]:
                                if aa==a: nxt.add((q,np_))
                    ns=qs_state(nxt); outs.add((a,ns)); todo.append(ns)
                g[n][c]=frozenset(outs)
        else:
            for c,outs in O.g[n].items():
                o2=set()
                for a,ns in outs:
                    if ns is None: o2.add((a,None))
                    else:
                        m=node(ns); o2.add((a,m)); todo.append(m)
                g[n][c]=frozenset(o2)
    return Obj(g,start)
def canon(O):
    """minimise by bisimulation and renumber canonically; returns (key, Obj)"""
    S=list(reachable(O))
    # partition refinement
    def sig(s,part):
        return tuple(sorted((c,tuple(sorted((a, part.get(ns,-1) if ns is not None else -1) for a,ns in outs))) for c,outs in O.g[s].items()))
    part={s:0 for s in S}
    while True:
        sigs={s:(part[s],sig(s,part)) for s in S}
        ids={}; newp={}
        for s in S:
            newp[s]=ids.setdefault(sigs[s],len(ids))
        if len(ids)==len(set(part.values())): part=newp; break
        part=newp
    # canonical BFS numbering from start
    order={}; q=[part[O.start]]; order[part[O.start]]=0
    rep={}
    for s in S: rep.setdefault(part[s],s)
    while q:
        b=q.pop(0); s=rep[b]
        for c in sorted(O.g[s]):
            for a,ns in sorted(O.g[s][c],key=lambda x:(x[0],str(x[1]))):
                if ns is not None and part[ns] not in order:
                    order[part[ns]]=len(order); q.append(part[ns])
    g={}
    for b,i in order.items():
        s=rep[b]
        g[i]={c:frozenset((a,order[part[ns]] if ns is not None else None) for a,ns in outs) for c,outs in O.g[s].items()}
    key=tuple(sorted((i,tuple(sorted((c,tuple(sorted(o,key=str))) for c,o in g[i].items()))) for i in g))
    return key,Obj(g,0)

"""Overflow cascade over any chain of re-typing-table rows.
Objects: nondeterministic transducers (ai.Obj).  Pre-break: front calls restricted to the row's protocol, digit
values havocked (either encoding).  Post-break: exact, any A/C/D call.  Far end: blank tape, concrete for `depth`
calls, then vacuous (no answer)."""
import sys; sys.path.insert(0,'/tmp/w/ai')
import ai; ai.CALLS='ACD'
from ai import T, PROT, Obj, collapse, canon, reachable
PN={0:'Q0',1:'Q1',2:'Q2',3:'Q0d'}
# rows: name -> (encodings left->right (value0, value1) or (word,), ty, nx)
ROWS={'t0':(('1000','1010'),0,0),'t1':(('110',),0,0),'t2':(('00','10'),0,3),'t3':(('0110',),0,1),
 't4':(('000','010'),0,2),'t5':(('10',),0,2),'t6':(('0010','1010'),3,3),'t7':(('1010',),3,2),
 't8':(('100','101'),1,0),'t9':(('11',),1,0),'t10':(('0','1'),1,3),'t11':(('0100','0101'),1,1),
 't12':(('011',),1,1),'t13':(('00','01'),1,2),'t14':(('1',),1,2),'t15':(('1101',),2,0),
 't16':(('001','101'),2,3),'t17':(('0001','0101'),2,2),'t18':(('101',),2,2)}
CALLS='ACD'
HAVOC_POST=False
WHY=[]
def tw(w): return tuple(int(x) for x in w)
def compose(row,B,maxsteps=600,start_word=None):
    encs,ty,nx=ROWS[row]; ty=PN[ty]
    alts={tw(e):[tw(x) for x in encs] for e in encs}
    if HAVOC_POST:
        for r2,(e2,_,_) in ROWS.items():
            if len(e2)==2:
                for e in e2: alts.setdefault(tw(e),set()).__ior__(set(tw(x) for x in e2)) if isinstance(alts.get(tw(e)),set) else alts.__setitem__(tw(e),set(alts.get(tw(e),[]))|set(tw(x) for x in e2))
    w0=tw(start_word or encs[-1])
    g={}; start=(w0,B.start,('pre',0)); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        g[st]={}
        pre=st[2][0]=='pre'
        calls=sorted(PROT[ty][st[2][1]].keys()) if pre else CALLS
        starts=alts.get(st[0],[st[0]]) if (pre or HAVOC_POST) else [st[0]]
        for c in calls:
            outs=set()
            frontier=[(w,st[1],len(w)-1,c,0) for w in starts]
            seen=set()
            while frontier:
                x=frontier.pop()
                if x in seen: continue
                seen.add(x)
                cl,bs,pos,q,n=x
                if n>maxsteps: outs.add(('ERR',None)); WHY.append(('steps',row,st)); continue
                if pos<0:
                    tr=B.g.get(bs,{}).get(q)
                    if tr is None: outs.add(('ERR',None)); WHY.append(('missing',row,st,cl,bs,q,B.g.get(bs))); continue
                    for a,nbs in tr:
                        if nbs is None: outs.add((a,None)); continue
                        frontier.append((cl,nbs,0,a,n+1))
                    continue
                if pos>=len(cl): outs.add((q,(cl,bs))); continue
                tt=T[(q,cl[pos])]
                if tt is None: outs.add(('HALT',None)); continue
                l=list(cl); l[pos]=tt[0]
                frontier.append((tuple(l),bs,pos+tt[1],tt[2],n+1))
            if not pre and any(a=='ERR' for a,_ in outs): continue
            o2=set()
            for a,ns in outs:
                if ns is None: o2.add((a,None)); continue
                if pre:
                    nxp=[p for aa,p in PROT[ty][st[2][1]][c] if aa==a]
                    ntr=('pre',nxp[0]) if nxp else ('post',1)
                else: ntr=('post',min(K,st[2][1]+1))
                s2=(ns[0],ns[1],ntr); o2.add((a,s2)); todo.append(s2)
            g[st][c]=frozenset(o2)
    return Obj(g,start)
def blank_end(depth):
    g={}; start=('',0); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        w,d=st; g[st]={}
        if d>=depth:
            for c in CALLS: g[st][c]=frozenset()
            continue
        for c in CALLS:
            pad=16; cl=[0]*pad+[int(x) for x in w]; pos=len(cl)-1; q=c; n=0; res=None
            while n<5000:
                if pos<0: cl=[0]*pad+cl; pos+=pad
                if pos>=len(cl): break
                tr=T[(q,cl[pos])]
                if tr is None: res='HALT'; break
                cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
            else: res='ERR'
            if res: g[st][c]=frozenset([(res,None)]); continue
            nw=''.join(map(str,cl)).lstrip('0'); ns=(nw,d+1)
            g[st][c]=frozenset([(q,ns)]); todo.append(ns)
    return Obj(g,start)
K=3
def may(s): return not (isinstance(s,tuple) and len(s)==3 and isinstance(s[2],tuple) and s[2][0]=='post' and s[2][1]<K)
def norm(O):
    key,C=canon(collapse(O,may)); return key,C
def end_then(depth,p):
    """blank far end, concrete for `depth` calls, then protocol p (phase 0) forever"""
    Q=ai.qchain(PN[p]); g=dict(Q.g); start=('',0); todo=[start]; seen=set()
    while todo:
        st=todo.pop()
        if st in seen: continue
        seen.add(st); w,d=st; g[st]={}
        for c in CALLS:
            pad=16; cl=[0]*pad+[int(x) for x in w]; pos=len(cl)-1; q=c; n=0; res=None
            while n<5000:
                if pos<0: cl=[0]*pad+cl; pos+=pad
                if pos>=len(cl): break
                tr=T[(q,cl[pos])]
                if tr is None: res='HALT'; break
                cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
            else: res='ERR'
            if res: g[st][c]=frozenset([(res,None)]); continue
            nw=''.join(map(str,cl)).lstrip('0')
            ns=(nw,d+1) if d+1<depth else Q.start
            g[st][c]=frozenset([(q,ns)])
            if d+1<depth: todo.append(ns)
    return Obj(g,start)
def run_call(cl,c):
    pad=16; cl=[0]*pad+list(cl); pos=len(cl)-1; q=c; n=0
    while n<5000:
        if pos<0: cl=[0]*pad+cl; pos+=pad
        if pos>=len(cl): return q,tuple(int(x) for x in ''.join(map(str,cl)).lstrip('0'))
        tr=T[(q,cl[pos])]
        if tr is None: return 'HALT',None
        cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
    return 'ERR',None
def satisfies(w,p,plus=4):
    P=PROT[PN[p]]; ph=0; done=0; w=tuple(w)
    while done<plus:
        calls=list(P[ph].keys())
        if len(calls)!=1: return False
        c=calls[0]; a,w=run_call(w,c)
        nx=[np_ for aa,np_ in P[ph][c] if aa==a]
        if not nx: return False
        ph=nx[0]
        if ph==0: done+=1
    return True
def qs_graph(members):
    """explicit graph of the abstract QS state over a set of (protocol name, phase)"""
    g={}; start=('QS',frozenset(members)); todo=[start]
    while todo:
        n=todo.pop()
        if n in g: continue
        g[n]={}
        for c in CALLS:
            ms=[(q,ph) for (q,ph) in n[1] if c in PROT[q][ph]]
            if not ms: continue
            answers=None
            for (q,ph) in ms:
                a_s=set(a for a,_ in PROT[q][ph][c]); answers=a_s if answers is None else answers&a_s
            outs=set()
            for a in answers:
                nxt=frozenset((q,np_) for (q,ph) in ms for aa,np_ in PROT[q][ph][c] if aa==a)
                ns=('QS',nxt); outs.add((a,ns)); todo.append(ns)
            g[n][c]=frozenset(outs)
    return g,start
def end_true(depth,plus=4):
    """blank far end: concrete for `depth` calls, then the protocols the written word satisfies"""
    g={}; start=((),0); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        w,d=st; g[st]={}
        for c in CALLS:
            a,nw=run_call(w,c)
            if nw is None: g[st][c]=frozenset([(a,None)]); continue
            if d+1<depth: ns=(nw,d+1); todo.append(ns)
            else:
                g[st][c]=frozenset([(a,('LEAF',nw))]); g[('LEAF',nw)]={c2:frozenset([('NEXT',None)]) for c2 in CALLS}; continue
            g[st][c]=frozenset([(a,ns)])
    return Obj(g,start)
def end_aware(p,Tr):
    """blank far end called in protocol p: concrete while its answers follow p, then Tr more concrete calls
    after the first answer outside p, then NEXT (the next overflow, left to the next analysis)"""
    P=PROT[PN[p]]
    g={}; start=((),('pre',0)); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        w,tr=st; g[st]={}
        if tr[0]=='pre': calls=list(P[tr[1]].keys())
        else: calls=CALLS
        for c in calls:
            a,nw=run_call(w,c)
            if nw is None: g[st][c]=frozenset([(a,None)]); continue
            if tr[0]=='pre':
                nx=[np_ for aa,np_ in P[tr[1]][c] if aa==a]
                if len(w)>40: g[st][c]=frozenset([('ERR',None)]); continue
                ntr=('pre',nx[0]) if nx else ('post',0)
            else: ntr=('post',tr[1]+1)
            if ntr[0]=='post' and ntr[1]>=Tr:
                g[st][c]=frozenset([(a,('LEAF',))]); g[('LEAF',)]={c2:frozenset([('NEXT',None)]) for c2 in CALLS}; continue
            ns=(nw,ntr); g[st][c]=frozenset([(a,ns)]); todo.append(ns)
    return Obj(g,start)

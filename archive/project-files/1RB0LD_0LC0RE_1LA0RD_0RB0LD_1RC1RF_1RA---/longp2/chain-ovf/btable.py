"""Symbolic break table for 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- (see README).
A region (concrete word) sits in front of a tape Y that answers Q0 +1 scripts; j scripts are normal, the next one
breaks (D->B, then C->a), and Y becomes a concrete word u in front of an abstract chain X of protocol p (room
assumed: X answers every protocol-p script). We run the machine on the region's cells for one incoming Q0 +1
script, for every way Y and X may choose between the protocol's alternatives, and record what comes out."""
import sys, collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/transient')
import cascade_auto as ca
T=ca.T; RW=ca.RW; PN=ca.PN
class Need(Exception): pass
class Bad(Exception): pass
class Choices:
    def __init__(s,v): s.v=v; s.i=0
    def get(s): return s.get_n(2)
    def get_n(s,n):
        if s.i<len(s.v): c=s.v[s.i]; s.i+=1; return c
        raise Need(n)
class Expand(Exception): pass
ROWS_OF={q:[(r,e) for r,e,ty,nx in RW if ty==q] for q in range(4)}
NXT={(r,e):nx for r,e,ty,nx in RW}
class X:
    def __init__(s,p,ch): s.p=p; s.n=0; s.st=None; s.ch=ch; s.log=[]
    def call(s,c):
        try: return s.call0(c)
        except Bad as b:
            if s.st is None and s.p in (2,3): raise Expand(b.args[0])
            raise
    def call0(s,c):
        p=s.p; st=s.st
        if p==3:
            if c=='D': a='B'
            elif c=='C': a='D'; s.n+=1
            else: raise Bad(('Q0d call',c))
        elif p==2:
            if c in 'AD': a='C'; s.n+=1
            else: raise Bad(('Q2 call',c))
        elif p==1:
            if st is None:
                if c!='A': raise Bad(('Q1 call',c,st))
                if s.ch.get()==0: a='B'; s.n+=1
                else: a='D'; s.st='g1'
            elif st=='g1':
                if c!='D': raise Bad(('Q1 call',c,st))
                a='B'; s.st='g2'
            elif st=='g2':
                if c!='C': raise Bad(('Q1 call',c,st))
                a='D'; s.st='g3'
            else:
                if c!='A': raise Bad(('Q1 call',c,st))
                a='B'; s.st=None; s.n+=1
        else:
            if c=='D' and st in (None,'d'): a='B'; s.st='d'
            elif c=='C' and st=='d':
                if s.ch.get()==0: a='E'; s.st=None; s.n+=1
                else: a='B'; s.st='cb'
            elif c=='C' and st=='cb': a='E'; s.st=None; s.n+=1
            else: raise Bad(('Q0 call',c,st))
        s.log.append((c,a)); return a
class Y:
    def __init__(s,j,a,ch):
        s.j=j; s.a=a; s.ch=ch; s.st=None; s.done=0; s.broken=False; s.log=[]
    def call(s,c):
        st=s.st
        if c=='D' and st in (None,'d'): a='B'; s.st='d'
        elif c=='C' and st=='d':
            if s.done<s.j:
                if s.ch.get()==0: a='E'; s.st=None; s.done+=1
                else: a='B'; s.st='cb'
            else: a=s.a; s.broken=True
        elif c=='C' and st=='cb': a='E'; s.st=None; s.done+=1
        else: raise Bad(('Y call',c,st,s.done))
        s.log.append((c,a)); return a
NORMAL={'D':('B',),'C':('E','B')}
def run_once(rword,j,kind,v,script=None):
    a,p,u=kind
    ch=Choices(v); Yo=Y(j,a,ch); st={'cells':[int(x) for x in rword],'beh':Yo,'X':None,'exp':[]}
    steps=[0]
    def call_in(c):
        cells=st['cells']; pos=len(cells)-1; s=c
        while pos<len(st['cells']):
            cells=st['cells']
            if pos<0:
                beh=st['beh']
                try: ans=beh.call(s)
                except Expand:
                    opts=ROWS_OF[beh.p]
                    i=ch.get_n(len(opts)); r,e=opts[i]
                    st['exp'].append(r+':'+e)
                    st['cells']=[int(x) for x in e]+cells; nx=NXT[(r,e)]
                    st['X']=X(nx,ch); st['beh']=st['X']; pos=len(e)-1; continue
                if beh is Yo and Yo.broken and st['X'] is None:
                    st['X']=X(p,ch); st['beh']=st['X']
                    st['cells']=[int(x) for x in u]+cells; pos=len(u)
                else: pos=0
                s=ans; continue
            tr=T[(s,cells[pos])]
            if tr is None: raise Bad('HALT')
            cells[pos]=int(bool(tr[0])); s=tr[2]; pos+=tr[1]; steps[0]+=1
            if steps[0]>200000: raise Bad('LONG')
        return s
    ex=[]
    r=call_in('D'); ex.append(('D',r))
    if r=='B':
        r=call_in('C'); ex.append(('C',r))
        if r=='B': r=call_in('C'); ex.append(('C',r))
    normal = [x[1] for x in ex] in (['B','E'],['B','B','E'])
    Xo=st['X']
    return dict(ex=tuple(ex),normal=normal,cells=''.join(map(str,st['cells'])),
                broken=Yo.broken, xn=Xo.n if Xo else 0, xlog=tuple(Xo.log) if Xo else (), ylog=tuple(Yo.log),
                choices=tuple(v[:ch.i]),exp=tuple(st['exp']),xp=Xo.p if Xo else None)
def run_all(rword,j,kind):
    outs=[]; stack=[[]]
    while stack:
        v=stack.pop()
        try: outs.append(run_once(rword,j,kind,v))
        except Need as e:
            for c in range(e.args[0]-1,-1,-1): stack.append(v+[c])
        except Bad as e: outs.append(dict(bad=e.args[0],choices=tuple(v)))
    return outs
def split(cells,p):
    """(u', front protocol) readings: cells = v + u' with v table rows over X(p); shortest u' first"""
    n=len(cells); ok=[set() for _ in range(n+1)]; ok[0]={p}
    back=[dict() for _ in range(n+1)]
    for jj in range(1,n+1):
        for r,e,ty,nx in RW:
            L=len(e)
            if L<=jj and nx in ok[jj-L] and cells[jj-L:jj]==e:
                ok[jj].add(ty); back[jj].setdefault(ty,(r,jj-L,nx))
    for jj in range(n,-1,-1):
        if ok[jj] and (jj>0):
            res=[]
            for ty in sorted(ok[jj]):
                rows=[]; k=jj; t=ty
                while k>0: r,k2,nx=back[k][t]; rows.append(r); k=k2; t=nx
                res.append((cells[jj:],ty,tuple(rows[::-1])))
            return res
    return [(cells,p,())]

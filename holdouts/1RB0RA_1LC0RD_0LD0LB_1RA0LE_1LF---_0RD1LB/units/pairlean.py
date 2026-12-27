#!/usr/bin/env python3
"""Lean for the pair rule: what one visit of the head does to a unit of any length, and the ranks for two units.

usage: python3 pairlean.py           rewrite the generated parts of ../lean/PairShapes.lean and ../lean/PairRule.lean
       python3 pairlean.py --check   only compare them
       python3 pairlean.py --table   the settled gaps mod 4 for each pair of classes

The units are 11 families, each with a free middle of alternating cells.  A visit is run symbolically: the middle is
i + 4m + j cells and the block of 4m cells is crossed as a whole.  Every visit is a chain of at most 11 pieces, each
a fixed number of steps (`rfl` in Lean) or one crossing of the block (`cross_right`, `cross_left`).
"""
import os
import re
import sys

HERE=os.path.dirname(os.path.abspath(__file__))
W={0:((1,1,1),(0,1,0)),1:((1,-1,2),(0,1,3)),2:((0,-1,3),(0,-1,1)),3:((1,1,0),(0,-1,4)),4:((1,-1,5),None),5:((0,1,3),(1,-1,1))}
S='ABCDEF'; BIT=[1,0,1,0]; ST=[0,0,1,3]
B=lambda c:'true' if c else 'false'
def al(b,n): return [(b+i)%2 for i in range(n)]
# view: (near word, first cell of the middle, constant of the middle length or None, far word)
RT={'z2':([0,0],None),'o2':([1,1],None),'z4':([0]*4,None),'u2e':([1]*3,0,0,[0,0]),'u2o':([1]*3,0,2,[0,0]),'u4e':([1]*3,0,0,[0]*4),'u4o':([1]*3,0,2,[0]*4)}
LT={'z2':([0,0],None),'o2':([1,1],None),'p':([1,1],0,2,[0]*3),'q':([0,0],1,1,[0]*3),'t':([0,0],1,2,[1]*3),'v':([0,0,1,0,1,1,1],0,1,[1]*3)}
def near(v): return v[0][0]
def far(v): return (v[3] if v[1] is not None else v[0])[-1]
def items(v,k,sym,i):
    """cells of a view with middle length 4*k+c; sym: k = M + k0, split i + 4M + j"""
    if v[1] is None: return list(v[0])
    n=4*k+v[2]
    if not sym: return v[0]+al(v[1],n)+v[3]
    j=n-i; return v[0]+al(v[1],i)+[('A',(v[1]+i)%2)]+al((v[1]+i)%2,j)+v[3]
class Fail(Exception): pass
def lean(it,T):
    out='';cl=0;buf=[]
    def flush():
        nonlocal out,cl,buf
        if buf: out+='app [%s] ('%', '.join(B(x) for x in buf); cl+=1; buf=[]
    for x in it:
        if isinstance(x,tuple): flush(); out+='alt %s (4 * m) ('%B(x[1]); cl+=1
        else: buf.append(x)
    flush(); return out+T+')'*cl
def run(left,right,s):
    """head reads right[0]; returns segments and the exit"""
    segs=[]; n=0; mode='R'
    cfg=lambda:(list(left),list(right),s,mode)
    cur=cfg(); tot=0
    while True:
        # right mode: head on right[0]; left mode: head on left[0]
        if mode=='L':
            if not left: segs.append(('r',n,cur,cfg())); return segs,'L',s
            if isinstance(left[0],tuple):
                b=left[0][1]; assert s==(2 if b else 1),'left phase'
                if n: segs.append(('r',n,cur,cfg()))
                c0=cfg(); right.insert(0,left.pop(0)); cur=cfg(); segs.append(('l',b,c0,cur)); n=0; continue
            right.insert(0,left.pop(0)); mode='R'
        if not right: segs.append(('r',n,cur,cfg())); return segs,'R',s
        if isinstance(right[0],tuple):
            b=right[0][1]; ps=[p for p in range(4) if ST[p]==s and BIT[p]==b]
            if not ps: raise Fail('turn at block')
            if n: segs.append(('r',n,cur,cfg()))
            c0=cfg(); left.insert(0,right.pop(0)); cur=cfg(); segs.append(('x',ps[0],c0,cur)); n=0; continue
        b=right.pop(0); t=W[s][b]; assert t is not None,'halt'; n+=1; tot+=1; s=t[2]
        if tot>5000: raise Fail('long')
        if t[1]==1: left.insert(0,t[0])
        else: right.insert(0,t[0]); mode='L'
def cfgs(c,Lt='L',Rt='R'):
    l,r,s,mode=c; return ('⟨%s, %s, .%s⟩' if mode=='R' else 'lcfg (%s) (%s) .%s')%(lean(l,Lt),lean(r,Rt),S[s])
def match(word,side):
    """word (concrete list) seen from near -> (shape,k)"""
    for n,v in (RT if side=='L' else LT).items():
        if v[1] is None:
            if word==v[0]: return n,None
        else:
            for k in range(8):
                if items(v,k,False,0)==word: return n,k
    raise Fail('no shape '+''.join(map(str,word)))
def conc(it,M):
    o=[]
    for x in it: o+=al(x[1],4*M) if isinstance(x,tuple) else [x]
    return o
def strip(w):
    i=0
    while i+1<len(w) and w[i+1]!=w[i]: i+=1
    return i
def one(sh,q,k0,sym,i):
    side='L' if q is not None else 'R'; v=(RT if side=='L' else LT)[sh]
    it=items(v,k0,sym,i); f,l=near(v),far(v)
    ahead=it+al(1-l,4)
    if side=='L': a,b,s,mode0=al(f,4),ahead,ST[q],'R'
    else:
        # coming from the right: the left tape is the unit, the 4 pad cells of the right are already behind the head
        a,b,s=ahead,al(f,4),(2 if f else 1)
    left,right=list(a),list(b)
    if side=='L': segs,ex,s2=run(left,right,s)
    else: segs,ex,s2=runL(left,right,s)
    last=segs[-1][3]; stuff=last[1] if ex=='L' else last[0]
    r=[]
    for M in (3,4) if sym else (0,):
        w=conc(stuff,M); p1=strip(w); w2=w[p1:]; p2=strip(w2[::-1]); core=w2[:len(w2)-p2]; r.append((match(core,ex),p1,p2))
    if sym:
        (n1,k1),p1,p2=r[0]; (n2,k2),p1b,p2b=r[1]; assert n1==n2; dk=None if k1==k2 else k1-3
        if k1 is not None and k2!=k1: assert k2==k1+1
        dn=p1b-p1; df=p2b-p2; assert (dn,df) in((0,0),(4,0),(0,4)) , (dn,df)
        res=(n1,k1 if dk is None else ('m',dk),p1-3*dn,p2-3*df,(dn,df))
    else: (n1,k1),p1,p2=r[0]; res=(n1,k1,p1,p2,(0,0))
    return segs,ex,s2,res
def runL(left,right,s):
    # start in left mode
    segs=[]; 
    if isinstance(left[0],tuple): raise Fail('x')
    c0=(list(left),list(right),s,'L'); right.insert(0,left.pop(0))
    sg,ex,s2=run(left,right,s)
    k,n,c1,c2=sg[0]; assert k=='r'; sg[0]=(k,n,c0,c2); return sg,ex,s2

PAR={'u2e','u2o','u4e','u4o','p','q','t','v'}
def cases():
    for side,D in (('L',RT),('R',LT)):
        for sh,v in D.items():
            for q in ([q for q in range(4) if BIT[q]==near(v)] if side=='L' else [None]):
                if v[1] is None: yield side,sh,q,None,one(sh,q,0,False,0),None; continue
                ok=None
                for k0 in range(0,3):
                    for i in range(0,4*k0+v[2]+1):
                        try: ok=(k0,i,one(sh,q,k0,True,i)); break
                        except (Fail,AssertionError): pass
                    if ok: break
                assert ok,(sh,q)
                for c in range(ok[0]): yield side,sh,q,c,one(sh,q,c,False,0),None
                yield side,sh,q,('m',ok[0]),ok[2],ok[1]
def shp(n,k):
    if n not in PAR: return '.'+n
    if k is None: return '.'+n
    if isinstance(k,tuple): return '(.%s %s)'%(n,'m' if k[1]==0 else '(m + %d)'%k[1])
    return '(.%s %d)'%(n,k)
def num(r,d): return str(r) if not d else '(%d + 4 * m)'%r
def phase(s2,stuff):
    x=stuff[0]; assert not isinstance(x,tuple); p=[p for p in range(4) if ST[p]==s2 and BIT[p]==x]; assert len(p)==1; return p[0]
def emit():
    th=[]; tl=[]; tr=[]
    for side,sh,q,k,(segs,ex,s2,(n1,k1,p1,p2,(d1,d2))),i in cases():
        sym=isinstance(k,tuple); last=segs[-1][3]; stuff=last[1] if ex=='L' else last[0]
        # near pad p1, far pad p2; on the right exit the near pad is the right one
        x,y=((p1,d1),(p2,d2)) if ex=='L' else ((p2,d2),(p1,d1))
        j=phase(s2,stuff) if ex=='R' else 0
        out='⟨%s, %s, %s, %s, %d⟩'%('true' if ex=='R' else 'false',shp(n1,k1),num(*x),num(*y),j)
        pat=shp(sh,k)
        (tl if side=='L' else tr).append('  | %s%s => some %s'%(pat,', %d'%q if side=='L' else '',out))
        nm='hit_%s%s%s'%(sh,'_%d'%q if q is not None else '_r','' if not isinstance(k,int) or sh not in PAR else '_at%d'%k)
        args='(m : Nat) ' if sym else ''
        fst,las=(near,far) if side=='L' else (far,near); v=(RT if side=='L' else LT)[sh]; f,l=fst(v),las(v)
        if side=='L': start='⟨alt %s 4 L, rt %s (alt %s 4 R), st %d⟩'%(B(f),pat,B(1-l),q)
        else: start='lcfg (lt %s (alt %s 4 L)) (alt %s 4 R) (lst %s)'%(pat,B(1-f),B(l),B(l))
        v1=(RT if ex=='L' else LT)[n1]; f1,l1=(near(v1),far(v1)) if ex=='L' else (far(v1),near(v1))
        if ex=='L': end='lcfg L (pre %s %s (rt %s (alt %s %s R))) (lst (%s ^^ odd %s))'%(B(f1),num(*x),shp(n1,k1),B(1-l1),num(*y),B(f1),num(*x))
        else: end='⟨pre %s %s (lt %s (alt %s %s L)), R, st %d⟩'%(B(l1),num(*y),shp(n1,k1),B(1-f1),num(*x),j)
        t='theorem %s %s(L R : Tape) : ∃ n, 0 < n ∧ steps n (%s) =\n    some (%s) := by\n'%(nm,args,start,end)
        if not sym:
            n=segs[0][1]; t+='  exact ⟨%d, by decide, rfl⟩\n'%n
        else:
            tot=' + '.join('4 * m' if g[0]!='r' else str(g[1]) for g in segs)
            for z,g in enumerate(segs):
                hd='steps %s (%s) = some (%s)'%('(4 * m)' if g[0]!='r' else g[1],cfgs(g[2]),cfgs(g[3]))
                pf='rfl' if g[0]=='r' else 'cross_right %d m _ _'%g[1] if g[0]=='x' else 'cross_left %s m _ _'%B(g[1])
                t+='  have h%d : %s := %s\n'%(z,hd,pf)
            ch='h%d'%(len(segs)-1)
            for z in range(len(segs)-2,-1,-1): ch='(steps_seq trans h%d %s)'%(z,ch)
            # start: view with the block
            S0='lcfg (%s) (%s) .%s'%(lean(segs[0][2][0],'L'),lean(segs[0][2][1],'R'),S[segs[0][2][2]]) if side=='R' else cfgs(segs[0][2])
            nn=4*k[1]+v[2]
            mk='m' if k[1]==0 else '(m + %d)'%k[1]
            mid=lambda c:'4 * %s'%mk if c==0 else '4 * %s + %d'%(mk,c)
            t+='  have e0 : (%s : Config) = %s := by\n    simp only [rt, lt]; rw [alt_split %s %d m %d (%s) (by omega)]; rfl\n'%(start,S0,B(v[1]),i,nn-i,mid(v[2]))
            E1=cfgs(segs[-1][3])
            a=[z for z,g in enumerate(stuff) if isinstance(g,tuple)][0]
            if d1 or d2:
                if d1: ii,jj=a,p1-a
                else:
                    z=len(stuff)-1-a; jj=z; ii=p2-jj
                pp=d1>0  # the near pad is written with pre
                b=(B(f1 if ex=='L' else l1) if pp else B((1-l1) if ex=='L' else (1-f1)))
                rw=lambda ii,jj:'rw [%s_split %s %d m %d (%s) (by omega)%s]'%('pre' if pp else 'alt',b,ii,jj,num(p1 if d1 else p2,4)[1:-1],', odd_add %d (4 * m), odd_four'%p1 if pp else '')
            else:
                v1n=4*k1[1]+v1[2]; ii=a-p1-len(v1[0]); jj=v1n-ii
                mk1='m' if k1[1]==0 else '(m + %d)'%k1[1]
                rw=lambda ii,jj:'simp only [rt, lt]; rw [alt_split %s %d m %d (%s) (by omega)]'%(B(v1[1]),ii,jj,'4 * %s'%mk1+(' + %d'%v1[2] if v1[2] else ''))
            T_='L' if ex=='R' else 'R'
            frame=lambda x:'⟨%s, R, .%s⟩'%(x,S[s2]) if ex=='R' else 'lcfg L (%s) .%s'%(x,S[s2])
            head='  have e1 : (%s : Config) = %s := by\n    '%(end,E1)
            bb=stuff[a][1]; tail=stuff[a+1:]
            if ii>=0 and jj>=0: t+=head+rw(ii,jj)+'; rfl\n'
            elif ii==-1:   # move the block one cell to the far side
                assert tail[0]==bb
                t+='  have sh : %s = %s := alt_shift %s 1 m _\n'%(lean(stuff[a:],T_),lean([bb,('A',1-bb)]+tail[1:],T_),B(bb))
                t+=head+rw(0,jj-1)+'\n    exact congrArg (fun X : Tape => (%s : Config)) sh.symm\n'%frame(lean(stuff[:a],'X'))
            else:          # move the block one cell to the near side
                c=stuff[a-1]; assert jj==-1 and c==1-bb
                t+='  have sh : %s = %s := alt_shift %s 1 m _\n'%(lean([('A',c),c]+tail,T_),lean([c]+stuff[a:],T_),B(c))
                t+=head+rw(ii-1,0)+'\n    exact congrArg (fun X : Tape => (%s : Config)) sh\n'%frame(lean(stuff[:a-1],'X'))
            t+='  exact ⟨%s, by omega, by rw [e0, e1]; exact steps_congr trans (by omega) %s⟩\n'%(tot,ch)
        th.append((nm,t,sym))
    return th,tl,tr

# ---- the finite part: classes of units (m = 0 apart), ranks, the table of settled gaps
LC=['Z2','O2','Z4','U2e0','U2e+','U2o0','U2o+','U4e0','U4e+','U4o0','U4o+']
RC=['Z2','O2','P0','P+','Q0','Q+','T0','T+','V0','V+']
def cls(n,k): return n.capitalize()+('' if n not in PAR else '+' if k else '0')
def visits():
    """class, side, phase -> what a visit gives: class, exit, phase, change of the free cells left and right mod 4"""
    T={}
    for side,D in (('L',RT),('R',LT)):
        for sh,v in D.items():
            for k in (range(6) if sh in PAR else [0]):
                for q in ([q for q in range(4) if BIT[q]==near(v)] if side=='L' else [None]):
                    segs,ex,s2,(n1,k1,p1,p2,_)=one(sh,q,k,False,0)
                    x,y=(p1,p2) if ex=='L' else (p2,p1)
                    j=(phase(s2,segs[-1][3][0])-y)%4 if ex=='R' else None
                    T.setdefault((cls(sh,k),side,q),set()).add((cls(n1,k1),ex,j,x%4,y%4))
    return T
TR=visits()
f0=lambda c:int(({'Z2':'0','O2':'1','Z4':'0'}.get(c) or ('0' if c[0] in 'PQ' else '1')))
last=lambda c:1 if c[0]in 'OP' else 0
def ok(k,a,N,b): return (1-last(a)+N+k)%2==f0(b)   # in kinds 1 and 3 the head is in the gap, whose cells are flipped
def succ(s):
    mode,a,N,b,q=s; o=[]
    if mode==0:
        for q in range(4):
            if BIT[q]==f0(a):
                for a2,ex,j,dl,dr in TR[a,'L',q]:
                    N2=(N+dr)%4; o.append((0,a2,N2,b,0) if ex=='L' else (1,a2,N2,b,(j+N2)%4))
    elif mode==1:
        for b2,ex,j,dl,dr in TR[b,'L',q]: o.append((2 if ex=='R' else 3,a,(N+dl)%4,b2,0))
    elif mode==2:
        for b2,ex,j,dl,dr in TR[b,'R',None]: o.append((2 if ex=='R' else 3,a,(N+dl)%4,b2,0))
    else:
        for a2,ex,j,dl,dr in TR[a,'R',None]:
            N2=(N+dr)%4; o.append((0,a2,N2,b,0) if ex=='L' else (1,a2,N2,b,(j+N2)%4))
    return o
MODES=[(LC,LC),(RC,LC),(RC,RC),(RC,LC)]
def ranks():
    # every coherent state of every kind, not only those met from a start on the left
    S={(k,a,N,b,q) for k,(A,B) in enumerate(MODES) for a in A for b in B for N in range(4) if ok(k,a,N,b)
       for q in (range(4) if k==1 else [0]) if k!=1 or BIT[q]==f0(b)}
    E={s:succ(s) for s in S}; assert all(t in S for s in S for t in E[s])
    def reach(s):
        seen={s}; st=[s]
        for u in st:
            for t in E[u]:
                if t not in seen: seen.add(t); st.append(t)
        return seen
    R={s:reach(s) for s in S}
    core=min(R.values(),key=len); assert all(R[s]==core for s in core) and all(core<=R[s] for s in S)
    # rank 0: no unsettled state with the head outside on the left can follow; otherwise 1 + the most ways right
    # through the gap that can still come before such a state
    rk={s:0 for s in S}
    while True:
        new={}
        for s in S:
            m=max(rk[t] for t in E[s]); m+=(m>0 and s[0]==1)
            new[s]=max(m,int(s[0]==0 and s not in core))
        if new==rk: break
        rk=new; assert max(rk.values())<50
    return S,core,rk

def middle():
    th,tl,tr=emit()
    return 'set_option linter.unusedSimpArgs false\n'+'\n'.join(t for _,t,_ in th)+OUT%('\n'.join(tl),'\n'.join(tr))
OUT="""
/-- What one visit of the head does: the side it leaves on, the new shape, the free cells left and right of
the new unit (4 and 4 before the visit), and for an exit on the right the phase. -/
structure Out where
  right : Bool
  s : Sh
  x : Nat
  y : Nat
  j : Nat

/-- The head comes from the left, in phase `q` at the first cell of the unit. -/
def hitL : Sh → Nat → Option Out
%s
  | _, _ => none

/-- The head comes from the right. -/
def hitR : Sh → Option Out
%s
  | _ => none
"""
def digits():
    S,core,rk=ranks(); out=[]
    for k,(A,B) in enumerate(MODES):
        v=i=0
        for a in A:
            for b in B:
                for N in range(4):
                    for q in (range(4) if k==1 else [0]): v|=rk.get((k,a,N,b,q),7)<<(3*i); i+=1
        out.append('def D%d : Nat := %s\n'%(k,hex(v)))
    return '\n'.join(out)
def put(name,text,check):
    path=os.path.join(HERE,'..','lean',name); old=open(path).read()
    a,b='-- generated by units/pairlean.py: begin\n','-- generated by units/pairlean.py: end\n'
    new=old[:old.index(a)+len(a)]+text+old[old.index(b):]
    if new==old: print(name,'as generated')
    elif check: sys.exit(name+' differs from what this program writes')
    else: open(path,'w').write(new); print(name,'rewritten')
if __name__=='__main__':
    if '--table' in sys.argv:
        S,core,rk=ranks(); print(len(S),'states of two units,',len(core),'settled, largest rank',max(rk.values()))
        for a in LC: print(a.ljust(5),' '.join((''.join(str(N) for N in range(4) if (0,a,N,b,0) in core) or '-').rjust(4) for b in LC))
        sys.exit()
    put('PairShapes.lean',middle(),'--check' in sys.argv); put('PairRule.lean',digits(),'--check' in sys.argv)

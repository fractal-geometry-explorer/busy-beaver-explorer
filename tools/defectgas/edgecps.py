# edgecps: a closed set of configurations that keeps the edge of the visited tape exact.
# Cells never visited are a third symbol '_' (read as 0).  While the head is within Z cells of the outermost visited
# cell on the chosen side, the abstract configuration holds those Z cells exactly (the *edge zone*); farther away it
# is an n-gram closed position set (the n cells on each side of the head, with sets of the n-grams seen).  When the
# head leaves the zone its exact word is stored, and a head coming back may re-enter any stored zone word whose last
# n cells match.  If the closure contains no halting configuration, the machine never halts from blank tape.
# With --from T the closure starts from the real configuration at step T (its zone word and n-grams) instead of the
# blank tape, which keeps the small tapes of the first steps out of the abstraction; the steps before T are a plain run.
# usage: python3 edgecps.py MACHINE SIDE(L|R) Z n [limit] [--from T] [--trace]
import sys
from coltree import parse
B_='_'
def mirror(T):
    return {k:(None if v is None else (v[0],-v[1],v[2])) for k,v in T.items()}
PAR={}
def closure(T,Z,n,limit=3000000,log=None,seed=None):
    """edge on the left.  returns (configs, halting configs, LG, RG, ZS) or None at the limit"""
    blank=(B_,)*n
    LG=set();RG={blank};ZS=set()
    C=set();halts=set()
    if seed is None:
        init=('Z',(),0,B_,(),blank)
    else:
        init,LG0,RG0,ZS0=seed;LG|=LG0;RG|=RG0;ZS|=ZS0
    C.add(init)
    def ext(R):
        out=[]
        for z in ('0','1',B_):
            if R[-1]==B_ and z!=B_: continue
            nR=R[1:]+(z,)
            if nR in RG: out.append(nR)
        return out
    rounds=0
    while True:
        rounds+=1
        sizes=(len(LG),len(RG),len(ZS))
        todo=list(C)
        while todo:
            cfg=todo.pop()
            def add(k):
                if k not in C: C.add(k);todo.append(k);PAR[k]=cfg
            if cfg[0]=='Z':
                _,u,s,c,v,R=cfg
                tr=T[(s,0 if c==B_ else int(c))]
                if tr is None: halts.add(cfg);continue
                w,d,ns=tr;w=str(w)
                if d==1:
                    nu=u+(w,)
                    if v: add(('Z',nu,ns,v[0],v[1:],R))
                    elif len(nu)>=Z:
                        ZS.add(nu)
                        for nR in ext(R): add(('B',nu[-n:],ns,R[0],nR))
                    else:
                        for nR in ext(R): add(('Z',nu,ns,R[0],(),nR))
                else:
                    nv=(w,)+v
                    if u: nc=u[-1];nu=u[:-1]
                    else: nc=B_;nu=()
                    if len(nu)+1+len(nv)>Z:
                        RG.add(R);R=(nv[-1],)+R[:-1];nv=nv[:-1]
                    add(('Z',nu,ns,nc,nv,R))
            else:
                _,L,s,c,R=cfg
                tr=T[(s,0 if c==B_ else int(c))]
                if tr is None: halts.add(cfg);continue
                w,d,ns=tr;w=str(w)
                if d==1:
                    LG.add(L);nL=L[1:]+(w,)
                    for nR in ext(R): add(('B',nL,ns,R[0],nR))
                else:
                    RG.add(R);nR=(w,)+R[:-1]
                    for z in ('0','1'):
                        nL=(z,)+L[:-1]
                        if nL in LG: add(('B',nL,ns,L[-1],nR))
                    for zw in ZS:
                        if zw[-n:]==L: add(('Z',zw[:-1],ns,zw[-1],(),nR))
            if len(C)>limit: return None
        if log: log(rounds,len(C),len(LG),len(RG),len(ZS),len(halts))
        if sizes==(len(LG),len(RG),len(ZS)): break
    return C,halts,LG,RG,ZS
def show(cfg):
    if cfg[0]=='Z':
        _,u,s,c,v,R=cfg
        return 'zone  |'+''.join(u)+'['+'ABCDEF'[s]+']'+c+''.join(v)+'|'+''.join(R)
    _,L,s,c,R=cfg
    return 'bulk  '+''.join(L)+'['+'ABCDEF'[s]+']'+c+''.join(R)
def real_seed(T,Z,n,t0):
    """the real configuration at the first step >= t0 where the head is more than Z+n cells from the left edge, abstracted"""
    tape={};p=0;st=0;lo=hi=0;k=0
    while True:
        if k>=t0 and p-lo>Z+n: break
        tr=T[(st,tape.get(p,0))]
        if tr is None: raise SystemExit('halts at step %d'%k)
        tape[p]=tr[0];p+=tr[1];st=tr[2];k+=1;lo=min(lo,p);hi=max(hi,p)
    g=lambda x:str(tape[x]) if lo<=x<=hi and x in tape else B_
    L=tuple(g(x) for x in range(p-n,p));R=tuple(g(x) for x in range(p+1,p+n+1))
    LG={tuple(g(x) for x in range(a,a+n)) for a in range(lo+Z-n,p-n+1)}
    RG={tuple(g(x) for x in range(a,a+n)) for a in range(p+1,hi+n+3)}
    ZS={tuple(g(x) for x in range(lo,lo+Z))}
    return (('B',L,st,g(p),R),LG,RG,ZS),k
if __name__=='__main__':
    M=sys.argv[1];side=sys.argv[2];Z=int(sys.argv[3]);n=int(sys.argv[4]);limit=int(sys.argv[5]) if len(sys.argv)>5 else 3000000
    T=parse(M)
    if side=='R': T=mirror(T)
    seed=None
    if '--from' in sys.argv:
        seed,k=real_seed(T,Z,n,int(float(sys.argv[sys.argv.index('--from')+1])));print('seeded with the real configuration at step',k)
    r=closure(T,Z,n,limit,seed=seed,log=lambda *a:print('round %d: %d configs, %d left grams, %d right grams, %d zone words, %d halting'%a,file=sys.stderr))
    if r is None: print('limit reached: no result');sys.exit(2)
    C,H,LG,RG,ZS=r
    print(f'{len(C)} configurations, {len(LG)} left {n}-grams, {len(RG)} right {n}-grams, {len(ZS)} zone words of {Z} cells, {len(H)} halting')
    for h in sorted(H,key=show)[:20]: print('  halting:',show(h))
    if H and '--trace' in sys.argv:
        h=sorted(H,key=show)[0];chain=[h]
        while chain[-1] in PAR: chain.append(PAR[chain[-1]])
        chain.reverse();print('  shortest-found path to it has',len(chain),'configurations; changes between zone and bulk:')
        for a,b in zip(chain,chain[1:]):
            if a[0]!=b[0]: print('   ',show(a),' -> ',show(b))
    if not H: print('CLOSED WITHOUT A HALT: the machine never halts from blank tape (if this program is right)')

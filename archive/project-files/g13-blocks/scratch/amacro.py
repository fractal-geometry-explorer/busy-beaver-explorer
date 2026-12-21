"""Automatic macro simulator: from one E-stop (E on a 0 with a 1 to its right) to the next, by symbolic runs of
templates (L context + K literal cells, R blocks as (11)^x + literal remainder, R context). Templates are cached."""
import sys
sys.path.insert(0,'/home/user/bbe/tools/py')
from bbtools.symtm import Config, run, Machine, NeedSplit, TouchContext, Halted, canon, _unroll_front, Rep, Ctx, Blank, Lin, lin
from sx import MS, estop

class Unknown(Exception): pass

def block_tokens(b, i, T):
    P=2
    if b < P+T+2: return [1]*b, None
    r = T + ((b - P - T) % 2)
    x = (b - P - r)//2
    return [1]*P+[Rep((1,1), Lin(f'x{i}'))] + [1]*r, x

def make_template(L, R, K, J, T):
    # L: list of cells (left of E's cell), R: list of blocks; config: L E> 0 R
    left=[]
    if len(L) <= K: left=[Blank()]+list(L)
    else: left=[Ctx('L')]+list(L[-K:])
    right=[0]; env={}
    for i,b in enumerate(R[:J]):
        tk,x = block_tokens(b,i,T)
        right += tk
        if x is not None: env[f'x{i}']=x
        if i < len(R)-1: right.append(0)
    if J >= len(R): right.append(Blank())
    else: right.append(Ctx('R'))
    return Config(left,4,right), env

def subst_cells(tokens, env):
    out=[]
    for t in tokens:
        if isinstance(t,int): out.append(t)
        elif isinstance(t,Rep): out.extend(list(t.word)*t.n.subs(env))
        else: out.append(t)
    return out

CACHE={}
STATS={}
def macro_step(M, L, R):
    """returns (L', R', steps, key)"""
    K,J,T=2,1,3
    for attempt in range(200):
        cfg,env=make_template(L,R,K,J,T)
        key=repr(cfg)
        if key in CACHE:
            res=CACHE[key]
        else:
            try:
                f=run(M,cfg.copy(),estop,max_moves=5000,rotate=True)
                res=('ok',f)
            except TouchContext as e:
                res=('touch',str(e))
            except NeedSplit as e:
                res=('split',str(e))
            except Halted as e:
                res=('halt',str(e))
            except RuntimeError as e:
                res=('long',str(e))
            CACHE[key]=res
        kind=res[0]
        if kind=='ok': break
        if kind=='touch':
            if res[1]=='L': K+=2
            elif res[1]=='R': J+=1
            else: raise Unknown(res)
        elif kind=='split': T+=2
        elif kind=='halt': return None,None,None,key
        else: raise Unknown((res,key))
    else: raise Unknown('attempts')
    f=res[1]
    STATS[key]=STATS.get(key,0)+1
    # rebuild concrete
    lt=f.left; 
    if isinstance(lt[0],Ctx): base=L[:len(L)-K]
    else: base=[]
    newL = base + [c for c in subst_cells(lt[1:],env)]
    rt=subst_cells(f.right,env)
    assert rt[0]==0
    tail=rt[-1]; cells=rt[1:-1]
    if isinstance(tail,Ctx): rest=R[J:]
    else: rest=[]
    # cells: blocks separated by single 0; if Ctx follows, cells end with the hole 0
    s=''.join(map(str,cells))
    parts=s.split('0')
    if isinstance(tail,Ctx):
        if any(p=='' for p in parts[:-1]): raise Unknown(('double zero in R',s[:80]))
        newR=[len(p) for p in parts[:-1]]+[len(parts[-1])+R[J]]+list(R[J+1:])
    else:
        s=s.rstrip('0'); parts=s.split('0')
        if any(p=='' for p in parts): raise Unknown(('double zero in R',s[:80]))
        newR=[len(p) for p in parts]
    # strip leading zeros of L (blank)
    i=0
    while i<len(newL) and newL[i]==0: i+=1
    newL=newL[i:]
    return newL,newR,f.steps.subs(env),key

if __name__=='__main__':
    m=sys.argv[1]; M=Machine.parse(MS[m]); nmax=int(sys.argv[2])
    L=[]; R=None
    # start from blank: run concrete until first E-stop
    from ev import run as crun
    ev=crun(m,'',10**6)

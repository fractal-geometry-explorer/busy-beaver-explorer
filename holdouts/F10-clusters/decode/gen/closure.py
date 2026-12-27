"""Shape closure for a Turing machine seen at 'descent turn' events (see oracle4.c).
A configuration is (L, R): cells left of the head and from the head on.  Written as RLE over tokens.
A template generalises every exponent >= BIG to a parameter.  For each template the map to the next event is
fitted as residue classes with affine exponents (trusted computation: fitted on samples, checked on more samples)."""
import os,subprocess,re,itertools,random,json,sys,time
from fractions import Fraction as Fr
from fitlib import solve_affine,fmt_aff
BIG=8
class Sys4:
    def __init__(s,machine,state,tokens,G=5,maxs=2e8):
        s.M=machine;s.st=state;s.tok=tokens;s.G=G;s.maxs=maxs
        s.order=sorted(tokens.items(),key=lambda kv:-len(kv[1]))
    def cells(s,rle): return ''.join(s.tok.get(t,t)*n for t,n in rle)
    def dec(s,c):
        out=[];i=0
        while i<len(c):
            for k,v in s.order:
                if c.startswith(v,i): out.append(k);i+=len(v);break
            else: out.append(c[i]);i+=1
        r=[]
        for x in out:
            if r and r[-1][0]==x: r[-1][1]+=1
            else: r.append([x,1])
        return [tuple(x) for x in r]
    def nxt(s,cfgs):
        """cfgs: list of (Lcells,Rcells) -> list of (Lcells,Rcells) or str"""
        inp=''.join(f"{s.M} {s.st} {s.G} {s.maxs} {L or '-'} {R}\n" for L,R in cfgs)
        out=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'oracle4')],input=inp,capture_output=True,text=True).stdout.strip().split('\n')
        res=[]
        for o in out:
            f=o.split()
            if f[0] in ('HALT','LIMIT','OOB','UNDO'): res.append(f[0])
            else: res.append(('' if f[2]=='-' else f[2],f[3]))
        return res
def show_rle(r): return ' '.join(t if n==1 else f'{t}^{n}' for t,n in r)
def tpl_of(S,L,R,special=()):
    """canonical template of a concrete config: (Ltpl,Rtpl) with items (tok, const|None), and the param values"""
    ps=[];out=[]
    for part in (L,R):
        tp=[]
        for t,n in S.dec(part):
            if n>=BIG: tp.append((t,None));ps.append(n)
            else: tp.append((t,n))
        out.append(tuple(tp))
    return tuple(out),tuple(ps)
def tpl_str(T,names='xyzuvwpq'):
    i=0;parts=[]
    for part in T:
        w=[]
        for t,c in part:
            if c is None: w.append(f'{t}^{names[i]}');i+=1
            else: w.append(t if c==1 else f'{t}^{c}')
        parts.append(' '.join(w))
    return parts[0]+' | '+parts[1]
def nparams(T): return sum(1 for part in T for t,c in part if c is None)
def inst(S,T,p):
    it=iter(p);cells=[]
    for part in T:
        cells.append(S.cells([(t,(next(it) if c is None else c)) for t,c in part]))
    return tuple(cells)
MODS=(1,2,3,4,6,8,12,16,24)
def fit(S,T,lo=16):
    r=nparams(T)
    if r==0:
        o=S.nxt([inst(S,T,())])[0]
        if isinstance(o,str): return (),{():o},[]
        d=(S.dec(o[0]),S.dec(o[1]))
        return (),{():(([t for t,_ in d[0]],[t for t,_ in d[1]]),[[[Fr(n)] for _,n in d[0]],[[Fr(n)] for _,n in d[1]]])},[]
    random.seed(7)
    if r==1: pts=[(x,) for x in range(lo,lo+120)]
    elif r==2: pts=[(x,y) for x in range(lo,lo+50) for y in range(lo,lo+50)]
    else: pts=[tuple(random.randrange(lo,lo+48) for _ in range(r)) for _ in range(9000)]
    res=S.nxt([inst(S,T,p) for p in pts])
    dres=[o if isinstance(o,str) else (S.dec(o[0]),S.dec(o[1])) for o in res]
    def try_mod(mv):
        cls={}
        for p,o in zip(pts,dres): cls.setdefault(tuple(x%m for x,m in zip(p,mv)),[]).append((p,o))
        rules={}
        for c,items in cls.items():
            o0=items[0][1]
            if isinstance(o0,str):
                if any(o!=o0 for _,o in items): return None
                rules[c]=o0;continue
            sig=([t for t,_ in o0[0]],[t for t,_ in o0[1]])
            for _,o in items:
                if isinstance(o,str) or ([t for t,_ in o[0]],[t for t,_ in o[1]])!=sig: return None
            if len(items)<r+2: return None
            P=[p for p,_ in items];coefs=[]
            for side in (0,1):
                cs=[]
                for j in range(len(sig[side])):
                    cf=solve_affine(P,[o[side][j][1] for _,o in items])
                    if cf is None: return None
                    cs.append(cf)
                coefs.append(cs)
            rules[c]=(sig,coefs)
        return rules
    for mv in sorted(itertools.product(MODS,repeat=r),key=lambda mv:(eval('*'.join(map(str,mv))),mv)):
        if eval('*'.join(map(str,mv)))>len(pts)//(r+2): break
        rules=try_mod(mv)
        if rules is not None:
            return mv,rules,[]
    return None
def predict(S,rule,p):
    if isinstance(rule,str): return rule
    sig,coefs=rule;out=[]
    for side in (0,1):
        rle=[]
        for t,cf in zip(sig[side],coefs[side]):
            v=sum(c*x for c,x in zip(cf,p))+cf[-1]
            if v.denominator!=1 or v<0: return None
            rle.append((t,int(v)))
        out.append(S.cells(rle))
    return tuple(out)
def norm(o):
    return o if isinstance(o,str) else (o[0].lstrip('0'),o[1].rstrip('0'))
def explore(S,start,maxT=400,log=sys.stderr):
    """start: list of concrete (L,R) cell configs.  returns dict template -> info"""
    DB={};queue=[];seen=set()
    def add(L,R,src):
        T,p=tpl_of(S,L,R)
        if T not in seen: seen.add(T);queue.append((T,src))
    for L,R in start: add(L,R,'start')
    while queue and len(DB)<maxT:
        T,src=queue.pop(0);r=nparams(T);t0=time.time()
        f=fit(S,T)
        if f is None:
            DB[T]={'fit':None,'src':src};print('NOFIT',tpl_str(T),file=log,flush=True);continue
        mv,rules,_=f
        # verification / successor enumeration on a grid including small values
        if r==0: pts=[()]
        elif r==1: pts=[(x,) for x in range(BIG,BIG+72)]
        elif r==2: pts=[(x,y) for x in range(BIG,BIG+56) for y in list(range(BIG,BIG+14))+[40,41,70,71]]+[(x,y) for x in (40,41,42,43,44,45,70,71,72,73,74,75) for y in range(BIG,BIG+56)]
        else:
            random.seed(3);pts=[tuple(random.choice([random.randrange(BIG,BIG+8),random.randrange(BIG,BIG+60)]) for _ in range(r)) for _ in range(1500)]
        res=S.nxt([inst(S,T,p) for p in pts]);bad=[];halts=[]
        for p,o in zip(pts,res):
            rule=rules[tuple(x%m for x,m in zip(p,mv))]
            pr=predict(S,rule,p)
            if isinstance(o,str):
                if o=='HALT': halts.append(p)
                if pr!=o: bad.append(p)
                continue
            if pr is None or isinstance(pr,str) or norm(pr)!=norm(o): bad.append(p)
            add(o[0],o[1],tpl_str(T))
        DB[T]={'fit':(mv,rules),'src':src,'bad':bad,'halts':halts}
        print(f'[{len(DB)}/{len(DB)+len(queue)}] {tpl_str(T)}  mod {mv} classes {len(rules)} bad {len(bad)} halts {len(halts)} ({time.time()-t0:.1f}s)',file=log,flush=True)
    return DB,queue
def rule_lines(S,T,info,names='xyzuvwpq'):
    out=[]
    if info['fit'] is None: return ['  (no fit)']
    mv,rules=info['fit']
    # merge classes with identical rule text
    txt={}
    for c in sorted(rules):
        v=rules[c]
        if isinstance(v,str): s=v
        else:
            sig,coefs=v
            s=' | '.join(' '.join(t if (cf[-1]==1 and all(x==0 for x in cf[:-1])) else f'{t}^({fmt_aff(cf,names)})' for t,cf in zip(sig[side],coefs[side])) for side in (0,1))
        txt.setdefault(s,[]).append(c)
    for s,cs in txt.items(): out.append(f'  {cs if len(cs)<=6 else str(cs[:6])[:-1]+", ...]"} -> {s}')
    return out

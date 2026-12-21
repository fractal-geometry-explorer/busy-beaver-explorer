import re,sys
sys.path.insert(0,'/home/user/eqv/p93'); sys.argv_saved=sys.argv; 
import importlib.util
spec=importlib.util.spec_from_file_location('p93',"/home/user/eqv/p93/parse93.py"); P93=importlib.util.module_from_spec(spec)
_a=sys.argv; sys.argv=['x','x','0']; spec.loader.exec_module(P93); sys.argv=_a
def runs_of(L):
    out=[]
    for w,n in L:
        k,v=w
        if k in('raw','DEF','w'): out.append((tuple(v),n))
        else:
            ds=[(tuple(P93.D(a)),c) for a,c in v]
            if k=='SW_DB': ds=ds[::-1]
            for _ in range(n): out+=ds
    return out
def load(fn,J):
    txt=open(fn).read()
    for b in re.split(r'(?=\("J\d+")',txt):
        mm=re.match(r'\("J(\d+)"',b)
        if not mm or mm.group(1)!=str(J): continue
        p=P93.P(P93.tok(b))
        while p.pk()!='Some': p.nx()
        p.nx()
        assert p.nx()=='('
        L=P93.parse_list(p,P93.run); f={}
        for key in ('r_raw','d_front','d_back','r_tail'):
            while p.pk()!=key: p.nx()
            p.nx(); f[key]=P93.parse_list(p,P93.run if key in('r_raw','r_tail') else P93.digit)
        while p.pk() not in ('RAW','MR','ML','MJ'): p.nx()
        m=p.nx(); mode=(m,) if m!='RAW' else ('RAW',p.nx(),p.nx())
        Lr=runs_of(L)
        Rr=runs_of(f['r_raw'])+[(tuple(P93.D(a)),c) for a,c in f['d_front']]+[(tuple(P93.D(a)),c) for a,c in reversed(f['d_back'])]+runs_of(f['r_tail'])
        return Lr,Rr,mode
def to_stacks(Lr,Rr,mode):
    """src-orientation (head config): returns L stack, cur, R stack, state letter. Lists nearest-first -> stacks top=end."""
    L=[(w,n) for w,n in Lr if n>0 and w][::-1]; R=[(w,n) for w,n in Rr if n>0 and w][::-1]
    m=mode[0]
    if m=='MR': q='A'; R.append(((0,1,0,0),1)); side=1
    elif m=='ML': q='B'; R.append(((1,),1)); side=0
    elif m=='MJ': q='C'; R.append(((1,0,0),1)); side=0
    else: q=mode[1]; side=1 if mode[2]=='R' else 0
    return L,R,side,q

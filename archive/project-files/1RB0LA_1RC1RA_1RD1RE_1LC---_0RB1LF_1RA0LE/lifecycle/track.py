# Token machine with lineage tracking of irregular quanta.
# Quanta: blocks (L), chain bodies k and gaps z (R), head c and head g.
# A quantum is irregular if its residue is not the generic one:
#   block b%4!=2; body k even or k==1; gap z%4!=2 (z=0 defect, z>=4 & 0 mod 4), end gap None is not irregular;
#   head c: at D generic c%4 in {1,2}, at S generic c%4==1; head g generic g%4==3 (None = end).
import sys, pickle
from collections import Counter, defaultdict
sys.setrecursionlimit(10000)

def tb(b): return 'B%d'%(b%4) if b%2==0 else 'Bodd'
def tk(k): return 'k1' if k==1 else ('ke' if k%2==0 else 'ko')
def tz(z):
    if z is None: return 'end'
    if z==0: return 'def'
    return 'z%d'%(z%4) if z%2==0 else 'zodd'
def tcD(c): return 'cD%d'%(c%4)
def tcS(c): return 'cS%d'%(c%4)
def tg(g): return 'gN' if g is None else ('g1' if g==1 else 'g%d'%(g%4))
def irr_b(b): return b%4!=2
def irr_k(k): return k==1 or k%2==0
def irr_z(z): return z is not None and z%4!=2
def irr_cD(c): return c%4 not in (1,2)
def irr_cS(c): return c%4!=1
def irr_g(g): return g is not None and g%4!=3

class Tracker:
    def __init__(self):
        self.nextfam=1
        self.fam={}   # fam id -> dict(birth=(step,rule,type,pos), path=[...])
        self.trans=Counter()  # (rule, in-signature, out-signature)
        self.births=Counter(); self.deaths=Counter(); self.paths=Counter()
        self.live=0
    def newfam(self,info):
        f=self.nextfam; self.nextfam+=1
        self.fam[f]=[info]
        return f

def run(T, trk, log_every=0, snapshot=None):
    # concrete start: reach first macro point by brute force
    sys.path.insert(0,'../parity-law/tokens'); import macro
    cells=[0]*200; h=100
    cells,h,kind,k0=macro.run_to_next(cells,h,0)
    typ,L0,c,g,R0=macro.from_tape(cells,h,kind)
    # quanta: [value, fam]
    L=[[b,None] for b in L0]
    R=[[k,None,z,None] for (k,z) in reversed(R0)]   # top at end
    C=[c,None]; G=[g,None]
    steps=k0; n=0
    trk.cur_typ=typ
    while steps<T:
        n+=1
        trk.n=n; trk.steps=steps
        typ=step_tracked(typ,L,C,G,R,trk)
        steps+=trk.cost
    return steps,n,(typ,L,C,G,R)

def emit(trk, rule, ins, outs):
    """ins: list of (role, value-type, fam, irregular?); outs: list of (role, type, irregular?, parentfams, setter)
    Assign families: an irregular output gets the (smallest) family of its irregular parents, or a new family (birth).
    Families of irregular inputs that pass to no irregular output die."""
    pass

def fam_flow(trk, rule, inputs, outputs):
    # inputs: list of (label, fam) for irregular inputs (fam not None)
    # outputs: list of (label, parents(list of input idx), is_irr) -> returns list of fams for outputs
    res=[]; used=set()
    for (lab,par,irr) in outputs:
        if not irr: res.append(None); continue
        pf=[inputs[i][1] for i in par if inputs[i][1] is not None]
        if pf:
            f=min(pf)
            for x in pf:
                used.add(x)
                if x!=f:
                    trk.fam[x].append(('merge->%d'%f,rule,lab,trk.n))
                    trk.fam[f].append(('absorb',rule,lab,trk.n))
            trk.fam[f].append((lab,rule,trk.n))
        else:
            ctx=trk.ctx
            f=trk.newfam(('birth',rule,lab,trk.n,trk.steps,ctx))
            trk.births[(rule,lab,ctx)]+=1
        res.append(f)
    for (lab,f) in inputs:
        if f is not None and f not in used and trk.fam.get(f) is not None and not any(r==f for r in res):
            trk.fam[f].append(('death',rule,lab,trk.n))
            trk.deaths[(rule,lab)]+=1
            finish(trk,f)
    return res

def finish(trk,f):
    p=trk.fam.pop(f)
    key=tuple(x[0] if x[0]!='death' else 'death:'+x[1]+':'+x[2] for x in p[1:])
    b=p[0]
    trk.paths[(b[1],b[2])+compress(key)]+=1

def compress(key):
    out=[]
    for x in key:
        if out and out[-1][0]==x: out[-1]=(x,out[-1][1]+1)
        else: out.append((x,1))
    return tuple('%s*%d'%(a,m) if m>1 else a for a,m in out)

def poprec(L):
    if L: return L.pop()
    return [0,None]

def context(L,R,C,G):
    # coarse location tag: distance (in chains) of head from right end, and L size bucket
    nr=len(R)
    return ('r%d'%min(nr,4), 'l%d'%min(len(L),3))

def push_chain(R,k,fk,g,fg,trk,rule,inputs,kpar,gpar):
    """push body k (parents kpar) and gap g-1 (parents gpar). returns nothing; handles merges."""
    if g is None:
        assert not R
        fams=fam_flow(trk,rule,inputs,[(tk(k),kpar,irr_k(k)),('end',gpar,False)])
        R.append([k,fams[0],None,None]); return
    z=g-1
    if z==1:
        top=R.pop()
        inputs2=inputs+[('R0body',top[1]),('R0gap',top[3])]
        i0=len(inputs)
        K=k+top[0]
        fams=fam_flow(trk,rule,inputs2,[(tk(K),kpar+gpar+[i0],irr_k(K)),(tz(top[2]),[i0+1],irr_z(top[2]))])
        R.append([K,fams[0],top[2],fams[1]]); return
    fams=fam_flow(trk,rule,inputs,[(tk(k),kpar,irr_k(k)),(tz(z),gpar,irr_z(z))])
    R.append([k,fams[0],z,fams[1]])

def step_tracked(typ,L,C,G,R,trk):
    trk.ctx=context(L,R,C,G)
    c,fc=C; g,fg=G
    if typ=='D':
        if c%2==1:
            trk.cost=c+5
            rule='Dodd'
            ins=[('c',fc),('g',fg)]
            push_chain(R,(c+1)//2,None,g,None,trk,rule,ins,[0],[1])
            C[0]=1; C[1]=None; G[0]=0; G[1]=None
            return 'S'
        rule='Deven'
        b2=poprec(L); b3=poprec(L)
        trk.cost=c+9+b2[0]
        ins=[('c',fc),('g',fg),('b2',b2[1]),('b3',b3[1])]
        # head outputs first computed with the push (single fam_flow call needs all outputs) -> do two calls
        nc=b3[0]+3; ng=b2[0]+1
        fams=fam_flow(trk,rule,[('b2',b2[1]),('b3',b3[1])],[(tcD(nc),[1],irr_cD(nc)),(tg(ng),[0],irr_g(ng))])
        push_chain(R,c//2,None,g,None,trk,rule,[('c',fc),('g',fg)],[0],[1])
        C[0]=nc; C[1]=fams[0]; G[0]=ng; G[1]=fams[1]
        return 'D'
    # S
    k,fk,z,fz=R.pop()
    if z is None:
        rule='Send'; trk.cost=2*k+2
        fams=fam_flow(trk,rule,[('c',fc),('k',fk)],[(tb(c+1),[0],irr_b(c+1)),(tcD(2*k),[1],irr_cD(2*k))])
        L.append([c+1,fams[0]]); C[0]=2*k; C[1]=fams[1]; G[0]=None; G[1]=None
        return 'D'
    if z==2:
        rule='S2'; trk.cost=2*k+1
        fams=fam_flow(trk,rule,[('c',fc),('k',fk),('z',fz)],[(tb(c+1),[0],irr_b(c+1)),(tcS(2*k-1),[1],irr_cS(2*k-1))])
        L.append([c+1,fams[0]]); C[0]=2*k-1; C[1]=fams[1]
        return 'S'
    if z in (1,3):
        raise Exception('HALT/odd at %d: %s'%(trk.n,(k,z)))
    if z>=4:
        rule='Sgap'; trk.cost=2*k+2
        fams=fam_flow(trk,rule,[('c',fc),('k',fk),('z',fz)],[(tb(c+1),[0],irr_b(c+1)),(tcD(2*k),[1],irr_cD(2*k)),(tg(z-3),[2],irr_g(z-3))])
        L.append([c+1,fams[0]]); C[0]=2*k; C[1]=fams[1]; G[0]=z-3; G[1]=fams[2]
        return 'D'
    # defect
    k2,fk2,z2,fz2=R.pop()
    if k==1:
        rule='Sdef1'
        b2=poprec(L); b3=poprec(L)
        trk.cost=c+b2[0]+9
        nk=k2+(c-1)//2
        ins=[('c',fc),('k',fk),('z',fz),('k2',fk2),('z2',fz2),('b2',b2[1]),('b3',b3[1])]
        nc=b3[0]+3; ng=b2[0]+1
        fams=fam_flow(trk,rule,ins,[(tcD(nc),[6],irr_cD(nc)),(tg(ng),[5],irr_g(ng)),(tk(nk),[0,3,1,2],irr_k(nk)),(tz(z2),[4],irr_z(z2))])
        R.append([nk,fams[2],z2,fams[3]]); C[0]=nc; C[1]=fams[0]; G[0]=ng; G[1]=fams[1]
        return 'D'
    if k2>=2:
        rule='Sdef'; trk.cost=4*k
        ng=2*k-3; nc=c+4
        ins=[('c',fc),('k',fk),('z',fz),('k2',fk2),('z2',fz2)]
        fams=fam_flow(trk,rule,ins,[(tcD(nc),[0],irr_cD(nc)),(tg(ng),[1,2],irr_g(ng)),(tk(k2-1),[3],irr_k(k2-1)),(tz(z2),[4],irr_z(z2))])
        R.append([k2-1,fams[2],z2,fams[3]]); C[0]=nc; C[1]=fams[0]; G[0]=ng; G[1]=fams[1]
        return 'D'
    rule='SdefL'; trk.cost=4*k
    nc=c+4
    if z2 is None:
        ng=None
        fams=fam_flow(trk,rule,[('c',fc),('k',fk),('z',fz),('k2',fk2)],[(tcD(nc),[0],irr_cD(nc))])
        C[0]=nc; C[1]=fams[0]; G[0]=None; G[1]=None
        return 'D'
    if z2==0: raise Exception('111')
    ng=2*k-2+z2
    fams=fam_flow(trk,rule,[('c',fc),('k',fk),('z',fz),('k2',fk2),('z2',fz2)],[(tcD(nc),[0],irr_cD(nc)),(tg(ng),[1,2,3,4],irr_g(ng))])
    C[0]=nc; C[1]=fams[0]; G[0]=ng; G[1]=fams[1]
    return 'D'

if __name__=='__main__':
    T=int(float(sys.argv[1]))
    trk=Tracker()
    steps,n,cfg=run(T,trk)
    print('steps',steps,'macro',n,'live fams',len(trk.fam))
    print('BIRTHS'); [print(' ',v,k) for k,v in trk.births.most_common()]
    print('DEATHS'); [print(' ',v,k) for k,v in trk.deaths.most_common()]
    print('PATHS'); [print(' ',v,' '.join(k)) for k,v in trk.paths.most_common(80)]
    pickle.dump((trk.births,trk.deaths,trk.paths,{f:p for f,p in trk.fam.items()}),open(sys.argv[2] if len(sys.argv)>2 else 'track.pkl','wb'))

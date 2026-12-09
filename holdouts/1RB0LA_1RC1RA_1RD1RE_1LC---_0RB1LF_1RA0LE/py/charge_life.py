# Charge life cycle of the token machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE (README "The charge life
# cycle"). Part 1: the token rules as arithmetic (no tape), checked against the tape replay of token_machine.py by
#   python3 py/charge_life.py check 30000000
# Part 2: charge tracking:
#   python3 py/charge_life.py run 2e10 out.pkl     (about 12 minutes; prints births, deaths, the transition table)
import sys, pickle

# ---- part 1: token rules ----
# Missing left blocks count as length 0 (the blank end).
class Halt(Exception): pass
class Odd(Exception): pass

def sym_push_chain(R, k, g):
    """push chain of k ones followed by g-1 zeros (g = head gap incl. head cell, None = blank)."""
    if g is None:
        assert not R
        return [(k, None)]
    z = g - 1
    if z == 1:                       # single 0 between: same chain
        k2, z2 = R[0]
        return [(k + k2, z2)] + R[1:]
    return [(k, z)] + R

def sym_pop2(L):
    L = list(L)
    b2 = L.pop() if L else 0
    b3 = L.pop() if L else 0
    return L, b2, b3

def sym_step(cfg):
    typ, L, c, g, R = cfg
    if typ == 'D':
        if c % 2 == 1:
            return ('S', L, 1, 0, sym_push_chain(R, (c + 1) // 2, g)), 'Dodd'
        L2, b2, b3 = sym_pop2(L)
        return ('D', L2, b3 + 3, b2 + 1, sym_push_chain(R, c // 2, g)), 'Deven'
    # S at R[0]
    (k, z), rest = R[0], R[1:]
    if z is None:
        return ('D', L + [c + 1], 2 * k, None, []), 'Send'
    if z == 2:
        return ('S', L + [c + 1], 2 * k - 1, 0, rest), 'S2'
    if z == 3 or z == 1:
        raise Halt(cfg)
    if z >= 4:
        return ('D', L + [c + 1], 2 * k, z - 3, rest), 'Sgap'
    # defect z == 0
    k2, z2 = rest[0]
    rest2 = rest[1:]
    if k == 1:
        L2, b2, b3 = sym_pop2(L)
        return ('D', L2, b3 + 3, b2 + 1, [(k2 + (c - 1) // 2, z2)] + rest2), 'Sdef1'
    if k2 >= 2:
        return ('D', L, c + 4, 2 * k - 3, [(k2 - 1, z2)] + rest2), 'Sdef'
    # k2 == 1: lone 1 after the defect, gaps merge
    if z2 is None:
        return ('D', L, c + 4, None, []), 'SdefL'
    if z2 == 0:
        raise Odd(('111', cfg))
    return ('D', L, c + 4, 2 * k - 2 + z2, rest2), 'SdefL'

# ---- part 2: charges ----
from collections import Counter, defaultdict

def sb(b): return b%4==0
def sk(k): return k%2==0
def sz(z): return z is not None and z%4==0
def scD(c): return c%4 in (0,3)
def scS(c): return c%4==3
def sg(g): return g is not None and g%4==1
def lab(kind,v):
    if kind=='b': return 'B%d'%v if v<=8 else 'B0'
    if kind=='k': return 'k%d'%v if v<=2 else 'ke'
    if kind=='z': return 'def' if v==0 else ('z4' if v==4 else 'z0')
    if kind=='cD': return 'cD%d'%(v%4)
    if kind=='cS': return 'cS3'
    if kind=='g': return 'g1' if v==1 else 'g5+'

class Bad(Exception): pass

class World:
    def __init__(s):
        s.nc=0; s.ch={}; s.ev=Counter(); s.life=Counter(); s.trans=Counter(); s.n=0; s.steps=0
        s.ages=defaultdict(list); s.done=[]
        s.maxlive=0; s.livehist=Counter()
    def born(s,where,kind,v):
        s.nc+=1; s.ch[s.nc]={'b':(where,s.n,s.steps),'p':[lab(kind,v)]}
        s.ev[('birth',where,lab(kind,v))]+=1
        return s.nc
    def move(s,cid,kind,v,rule):
        if cid is None: return None
        h=s.ch[cid]['p']; L=lab(kind,v)
        s.trans[(h[-1],rule,L)]+=1
        h.append(L); return cid
    def die(s,cid,how,lab_):
        c=s.ch.pop(cid); s.ev[('death',how,lab_)]+=1
        s.ages[(c['b'][0],how)].append(s.steps-c['b'][2])
        p=c['p']
        s.life[(c['b'][0],)+compress(p)+(how,)]+=1

def compress(p):
    out=[]
    for x in p:
        if out and out[-1][0]==x: out[-1]=(x,out[-1][1]+1)
        else: out.append((x,1))
    return tuple('%s*%d'%(a,m) if m>1 else a for a,m in out)

def poprec(L,W,which):
    if L: return L.pop()
    return [0, W.born('leftend-'+which,'b',0)]

def push_chain(R,k,ck,g,cg,W,rule):
    if g is None:
        if R: raise Bad('end push with R')
        R.append([k,W.move(ck,'k',k,rule),None,None]); return
    z=g-1
    if z==1:
        raise Bad('even g=2 merge at %d'%W.n)
    if z%2: raise Bad('odd gap pushed %d'%z)
    R.append([k,W.move(ck,'k',k,rule),z,W.move(cg,'z',z,rule)])

def check_cfg(W,typ,L,C,G,R):
    for b,c in L: assert (c is not None)==sb(b),(b,c)
    for k,ck,z,cz in R:
        assert (ck is not None)==sk(k); assert (cz is not None)==sz(z)
    if typ=='D': assert (C[1] is not None)==scD(C[0]); assert (G[1] is not None)==sg(G[0])
    else: assert (C[1] is not None)==scS(C[0])

def step(typ,L,C,G,R,W):
    c,cc=C; g,cg=G
    if typ=='D':
        if c%2==1:
            W.cost=c+5; push_chain(R,(c+1)//2,cc,g,cg,W,'Dodd')
            C[:]=[1,None]; G[:]=[0,None]; return 'S'
        b2=poprec(L,W,'b2'); b3=poprec(L,W,'b3')
        W.cost=c+9+b2[0]
        push_chain(R,c//2,cc,g,cg,W,'Deven')
        nc=b3[0]+3; ng=b2[0]+1
        C[:]=[nc,W.move(b3[1],'cD',nc,'Deven')]; G[:]=[ng,W.move(b2[1],'g',ng,'Deven')]
        return 'D'
    k,ck,z,cz=R.pop()
    if z is None:
        W.cost=2*k+2
        L.append([c+1,W.move(cc,'b',c+1,'Send')]); C[:]=[2*k,W.move(ck,'cD',2*k,'Send')]; G[:]=[None,None]; return 'D'
    if z==2:
        W.cost=2*k+1
        L.append([c+1,W.move(cc,'b',c+1,'S2')]); C[:]=[2*k-1,W.move(ck,'cS',2*k-1,'S2')]; return 'S'
    if z%2: raise Bad('HALT z=%d'%z)
    if z>=4:
        W.cost=2*k+2
        L.append([c+1,W.move(cc,'b',c+1,'Sgap')]); C[:]=[2*k,W.move(ck,'cD',2*k,'Sgap')]
        G[:]=[z-3,W.move(cz,'g',z-3,'Sgap')]; return 'D'
    # defect: cz is a charge
    k2,ck2,z2,cz2=R.pop()
    if k==1:
        b2=poprec(L,W,'b2'); b3=poprec(L,W,'b3')
        W.cost=c+b2[0]+9
        nk=k2+(c-1)//2
        W.die(cz,'Sdef1-defect','def')
        # body: charges of c and k2 combine
        if cc is not None and ck2 is not None:
            W.die(cc,'annih-Sdef1','cS3'); W.die(ck2,'annih-Sdef1','k'); nck=None
        else:
            src=cc if cc is not None else ck2
            nck=W.move(src,'k',nk,'Sdef1') if src is not None else None
        R.append([nk,nck,z2,cz2])
        nc=b3[0]+3; ng=b2[0]+1
        C[:]=[nc,W.move(b3[1],'cD',nc,'Sdef1')]; G[:]=[ng,W.move(b2[1],'g',ng,'Sdef1')]
        return 'D'
    W.cost=4*k
    nc=c+4
    if k2>=2:
        ng=2*k-3
        if ck2 is not None:      # defect + even chain annihilate
            W.die(cz,'annih-Sdef','def'); W.die(ck2,'annih-Sdef','k'); nk2c=None
            W.ev[('lone1' if k2==2 else 'oddchain',)] +=1
        else:
            nk2c=W.move(cz,'k',k2-1,'Sdef')
        R.append([k2-1,nk2c,z2,cz2])
        C[:]=[nc,W.move(cc,'cD',nc,'Sdef')]; G[:]=[ng,W.move(ck,'g',ng,'Sdef')]
        return 'D'
    if z2 is None:
        W.die(cz,'rightend','def')
        if ck is not None: W.die(ck,'rightend','k')
        C[:]=[nc,W.move(cc,'cD',nc,'SdefL')]; G[:]=[None,None]; return 'D'
    raise Bad('SdefL finite: defect, lone 1, gap %s at %d'%(z2,W.n))

def init():
    import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import token_machine as macro
    cells=[0]*200; h=100
    cells,h,kind,k0=macro.run_to_next(cells,h,0)
    typ,L0,c,g,R0=macro.from_tape(cells,h,kind)
    W=World(); W.steps=k0
    L=[[b,W.born('init','b',b) if sb(b) else None] for b in L0]
    R=[[k,W.born('init','k',k) if sk(k) else None,z,W.born('init','z',z) if sz(z) else None] for (k,z) in reversed(R0)]
    C=[c,(W.born('init','cD',c) if (scD(c) if typ=='D' else scS(c)) else None)]
    G=[g,W.born('init','g',g) if sg(g) else None]
    return typ,L,C,G,R,W

def check(T):
    """compare the arithmetic rules with the tape replay of token_machine.py"""
    import os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import token_machine as macro
    cells=[0]*200; h=100
    cells,h,kind,k=macro.run_to_next(cells,h,0)
    tot=k; n=0; cfg=macro.from_tape(cells,h,kind); kinds=Counter(); bad=0
    while tot<T:
        cells,h,kind,k2=macro.run_to_next(cells,h,3 if cfg[0]=='D' else 2)
        true=macro.from_tape(cells,h,kind)
        pred,r=sym_step(cfg); kinds[r]+=1
        if pred!=true: bad+=1
        cfg=true; tot+=k2; n+=1
    print('macro steps',n,'mismatches',bad,dict(kinds))

if __name__=='__main__':
    if sys.argv[1]=='check': check(int(float(sys.argv[2]))); sys.exit()
    T=int(float(sys.argv[2]))
    typ,L,C,G,R,W=init()
    while W.steps<T:
        W.n+=1
        typ=step(typ,L,C,G,R,W); W.steps+=W.cost
    print('steps',W.steps,'macro steps',W.n,'charges born',W.nc,'alive at the end',len(W.ch))
    for k,v in sorted(W.ev.items(),key=lambda x:-x[1]): print(' ',v,k)
    print('transitions of a charge (carrier, rule, new carrier):')
    for k,v in sorted(W.trans.items(),key=lambda x:-x[1]): print(' ',v,k)
    if len(sys.argv)>3: pickle.dump(W,open(sys.argv[3],'wb'))

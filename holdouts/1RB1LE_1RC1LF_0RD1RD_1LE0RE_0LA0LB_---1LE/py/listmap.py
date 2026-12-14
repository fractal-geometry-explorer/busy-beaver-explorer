"""The list map `stepL` of lean/Cycle.lean (round law and overflow law on lists of runs) in Python.

    python3 py/listmap.py            # the overflow law against the machine on 3,000 random tapes of runs 2 and 4,
                                     # (SixLaw.lean, 8 December) on 3,000 random tapes of runs 2, 4 and 6, and
                                     # (EightLaw.lean, 14 December) on 3,000 random tapes of runs 2 to 14
    python3 py/listmap.py iter N     # N steps of the list map from [1, 2, 1] (blank tape), overflows listed
"""
import sys, random
T = {('A', 0): (1, 1, 'B'), ('A', 1): (1, -1, 'E'), ('B', 0): (1, 1, 'C'), ('B', 1): (1, -1, 'F'),
     ('C', 0): (0, 1, 'D'), ('C', 1): (1, 1, 'D'), ('D', 0): (1, -1, 'E'), ('D', 1): (0, 1, 'E'),
     ('E', 0): (0, -1, 'A'), ('E', 1): (0, -1, 'B'), ('F', 1): (1, -1, 'E')}
def tailF(r): return [1] if not r else [r[0]+1]+r[1:]
def scanF(x):
    out=[]
    for i,r in enumerate(x):
        if r%2==0: out+= [1]*((r-2)//2)+[2]
        else: return out+[1]*(r//2)+tailF(x[i+1:])
    return None
def ovfShape(x):
    a,ws=0,[]
    for r in x:
        if r==2: a+=1
        else: ws=[a]+ws; a=0
    return a,ws
def midOutL(w,r): return [2]*w+[1,1]+tailF(r)
def firstOutL(w,r): return [1,1]+tailF(midOutL(w,r))
def sweepOutL(w,vs,r):
    for v in vs: r=midOutL(w,r); w=v
    return firstOutL(w,r)
def ovfL(a,ws):
    if not ws: return [1,2,1] if a==0 else [1,1]+tailF([2]*(a-1)+[1,1])
    if a==0:
        if len(ws)==1: return [1,1]+tailF([2]*ws[0]+[1,2,1])
        return sweepOutL(ws[1],ws[2:],[2]*ws[0]+[1,2,1])
    return sweepOutL(ws[0],ws[1:],[2]*(a-1)+[1,1])
# lean/SixLaw.lean: a run 6 closes the block like a 4 and leaves a block of a single 1 (group 'o').
def shapeG(x):
    a,gs=0,[]
    for r in x:
        if r==2: a+=1
        else: gs=[('n' if r==4 else 'o',a)]+gs; a=0
    return a,gs
def midOneL(w,r): return [2]*w+[1,2]+tailF(tailF(r))
def midGL(g,r): return midOutL(g[1],r) if g[0]=='n' else midOneL(g[1],r)
def sweepGL(g,hs,r):
    for h in hs: r=midGL(g,r); g=h
    return [1,1]+tailF(midGL(g,r))
def ovfLG(a,gs):
    if not gs: return ovfL(a,[])
    if a==0:
        k,w=gs[0]; base=[2]*w+([1,2,1] if k=='n' else [1,2,2,1])
        if len(gs)==1: return [1,1]+tailF(base)
        return sweepGL(gs[1],gs[2:],base)
    return sweepGL(gs[0],gs[1:],[2]*(a-1)+[1,1])
def ovfF6(x): return ovfLG(*shapeG(x))
def stepL(x):
    y=scanF(x)
    if y is not None: return 'R',[2]+y
    if all(r in (2,4,6,8,10) for r in x): return 'O',ovfF8(x)
    return 'X',None
def tm_next(x,maxsteps=10**7):
    s='0'+'0'.join('1'*r for r in x)
    tape={i:int(c) for i,c in enumerate(s)}
    h=0; st='E'; lo=0; k=0; hi=len(s)-1
    while k<maxsteps:
        c=tape.get(h,0)
        if (st,c) not in T: return 'HALT'
        w,d,ns=T[(st,c)]; tape[h]=w; h+=d; st=ns; k+=1
        lo=min(lo,h); hi=max(hi,h)
        if st=='E' and h==lo and tape.get(h,0)==0:
            cells=''.join(str(tape.get(i,0)) for i in range(lo+1,hi+1)).rstrip('0')
            return [len(p) for p in cells.split('0')] if cells else []
    return 'MAX'
# lean/EightLaw.lean (14 December 2026): runs 8 to 14 close the block like a 4 and leave two to five blocks of a
# single 1 (groups 't', 'h', 'f', 'v').  Their sweep merges the first run 1 of the swept part with the run after it
# (mrg); with four or five blocks it then runs a round's scan (scanF) over the swept part, which may find no odd
# run: then the machine halts and the map gives None.
def mrg(r):
    i=0
    while i<len(r) and r[i]==2: i+=1
    if i<len(r) and r[i]==1: return r[:i]+tailF(r[i+1:])
    return r
def dec(u): return [u[0]-1]+u[1:] if u else u
KIND={4:'n',6:'o',8:'t',10:'h',12:'f',14:'v'}
def shape8(x):
    a,gs=0,[]
    for r in x:
        if r==2: a+=1
        else: gs=[(KIND[r],a)]+gs; a=0
    return a,gs
def midGL8(g,r):
    k,w=g
    if k=='n': return midOutL(w,r)
    if k=='o': return midOneL(w,r)
    if k=='t': return [2]*w+[1,2,2,1]+mrg(r)
    if k=='h': return [2]*w+[1,2,2,2]+tailF(mrg(r))
    y=scanF(dec(mrg(r)))
    if y is None: return None
    return [2]*w+([1,2,2,2,2,1]+y if k=='f' else [1,2,2,2,2,2]+tailF(y))
ZB={'n':[1,2,1],'o':[1,2,2,1],'t':[1,2,2,2,1],'h':[1,2,2,2,2,1],'f':[1,2,2,2,2,2,1],'v':[1,2,2,2,2,2,2,1]}
def sweepGL8(g,hs,r):
    for h in hs:
        r=midGL8(g,r)
        if r is None: return None
        g=h
    r=midGL8(g,r)
    return None if r is None else [1,1]+tailF(r)
def ovfLG8(a,gs):
    if not gs: return ovfL(a,[])
    if a==0:
        k,w=gs[0]; base=[2]*w+ZB[k]
        if len(gs)==1: return [1,1]+tailF(base)
        return sweepGL8(gs[1],gs[2:],base)
    return sweepGL8(gs[0],gs[1:],[2]*(a-1)+[1,1])
def ovfF8(x): return ovfLG8(*shape8(x))
def stepL(x):
    y=scanF(x)
    if y is not None: return 'R',[2]+y
    if all(r in KIND or r==2 for r in x):
        z=ovfF8(x)
        return ('O',z) if z is not None else ('X',None)
    return 'X',None

if __name__=='__main__' and len(sys.argv)>2 and sys.argv[1]=='iter':
    x=[1,2,1]
    for i in range(int(sys.argv[2])):
        kind,y=stepL(x)
        if kind=='X': print('NONE at',i,x); break
        if kind=='O': print('overflow at step',i,'runs',len(x),sorted(set(x)))
        x=y
elif __name__=='__main__':
    rng=random.Random(5); bad=0
    for t in range(3000):
        x=[rng.choice([2,4]) for _ in range(rng.randint(1,12))]
        if tm_next(x)!=ovfL(*ovfShape(x)): bad+=1; print(x,tm_next(x),ovfL(*ovfShape(x)))
    print('overflow mismatches',bad)
    bad=0
    for t in range(3000):
        x=[rng.choice([2,2,4,6]) for _ in range(rng.randint(1,12))]
        if tm_next(x)!=ovfF6(x): bad+=1; print(x,tm_next(x),ovfF6(x))
    print('overflow mismatches with runs 6',bad)
    bad=0
    for t in range(3000):
        x=[rng.choice([2,2,2,4,6,8,10,12,14]) for _ in range(rng.randint(1,12))]
        y=tm_next(x); z=ovfF8(x)
        if (y if y!='HALT' else None)!=z: bad+=1; print(x,y,z)
    print('overflow mismatches with runs 6 to 14 (EightLaw.lean; None = halt)',bad)

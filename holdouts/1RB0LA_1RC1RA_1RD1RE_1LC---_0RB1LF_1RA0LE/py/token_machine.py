# Token-level macro model of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE.
# Macro points: 'D' = state D reading 0;  'S' = state C reading 1 after a right move (scan point).
# Config = (typ, L, c, g, R):
#   L = closed left blocks, far -> near (single 0 separators; blank before L[0]), c = open block (1s left of head, >=0)
#   for 'D': g = 0-run at head (head included) up to first 1 of R (None if blank to the right)
#   for 'S': g = 0 (head on first 1 of R)
#   R = list of chains (k, z): k ones at step 2, then z zeros (z=0: next chain adjacent, a '11'); last z = None (blank)
M="1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE"
DELTA={}
for i,p in enumerate(M.split('_')):
    for r in range(2):
        x=p[3*r:3*r+3]
        DELTA[(i,r)]=None if x[2]=='-' else (int(x[0]),1 if x[1]=='R' else -1,ord(x[2])-65)

class Bad(Exception): pass

def to_tape(cfg):
    typ,L,c,g,R=cfg
    cells=[0,0]
    for i,b in enumerate(L):
        cells+= [1]*b+[0]
    if not L: pass
    cells+=[1]*c
    h=len(cells)
    if typ=='D':
        cells+=[0]*(g if g is not None else 1)
    for (k,z) in R:
        for j in range(k):
            cells.append(1)
            if j<k-1: cells.append(0)
        if z is None: break
        cells+=[0]*z
    cells+=[0,0]
    return cells,h

def from_tape(cells,h,typ):
    cells=[0,0]+list(cells); h+=2
    # parse left
    i=h-1; c=0
    while i>=0 and cells[i]==1: c+=1; i-=1
    L=[]
    # now cells[i]==0 (separator) or blank
    while True:
        if i<1 or cells[i-1]==0:
            # check blank beyond
            if any(cells[:i]): raise Bad('left 0-run >1 inside: %s'%cells[:i+1])
            break
        j=i-1; b=0
        while j>=0 and cells[j]==1: b+=1; j-=1
        L.append(b); i=j
    L=L[::-1]
    n=len(cells)
    j=h
    if typ=='D':
        g=0
        while j<n and cells[j]==0: g+=1; j+=1
        if j>=n or not any(cells[j:]): return (typ,L,c,None,[])
    else:
        g=0
        if cells[h]!=1: raise Bad('S not on 1')
    R=[]
    while True:
        k=1
        while j+2<n and cells[j+1]==0 and cells[j+2]==1: k+=1; j+=2
        # after chain's last 1 at j
        z=0; q=j+1
        while q<n and cells[q]==0: z+=1; q+=1
        if q>=n or not any(cells[q:]): R.append((k,None)); break
        if z==0:
            pass
        R.append((k,z)); j=q
        if z==0 and q+1<n and cells[q+1]==1 and cells[q-1]==1:
            raise Bad('1-run >=3 on right')
    return (typ,L,c,g,R)

def run_to_next(cells,h,st,limit=10**7):
    # cells list, extend as needed; returns (cells,h,st,steps,kind)
    prevmove=0; k=0
    while k<limit:
        if h<0: cells[:0]=[0]*64; h+=64
        if h>=len(cells): cells+= [0]*64
        r=cells[h]
        if k>0:
            if st==3 and r==0: return cells,h,'D',k
            if st==2 and r==1 and prevmove==1: return cells,h,'S',k
        d=DELTA[(st,r)]
        if d is None: return cells,h,'HALT',k
        cells[h]=d[0]; h+=d[1]; prevmove=d[1]; st=d[2]; k+=1
    return cells,h,'LIMIT',k

def step(cfg):
    cells,h=to_tape(cfg)
    st=3 if cfg[0]=='D' else 2
    if cfg[0]=='S':
        # C reading 1 arrived from left: continue from here (prevmove irrelevant at k=0)
        pass
    cells,h,kind,k=run_to_next(cells,h,st)
    if kind in ('HALT','LIMIT'): return kind,k
    # trim
    return from_tape(cells,h,kind),k

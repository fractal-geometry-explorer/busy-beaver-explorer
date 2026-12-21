import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0RA_1LC0RE_0LD0LB_1LA1LF_1RA0LF_1LC---/py')
from rsim import Sim
T=8; OFF=8; BIGS=(4000,8004)

def bruns(s):
    """(startbit,len) runs of the visited tape incl. head, left to right."""
    out=[]
    for b,n in [tuple(x) for x in s.L]+[(s.h,1)]+[tuple(x) for x in reversed(s.R)]:
        if out and (out[-1][0]^((out[-1][1]-1)&1))!=b:
            out[-1]=(out[-1][0],out[-1][1]+n)
        else: out.append((b,n))
    return out

def wall_index(rr):
    for i in range(1,len(rr)):
        if rr[i][1]>=T: return i
    return None

def key_of(rr, extra):
    """abstract: first run bit + residue, short runs exact, wall residue; extra = head info."""
    w=wall_index(rr)
    ks=[('L',rr[0][0],rr[0][1]%4)]
    last = w if w is not None else len(rr)-1
    for i in range(1,last+1):
        b,n=rr[i]
        ks.append(('W',b,n%4) if n>=T else (b,n))
    if w is None: ks.append('END')
    return (extra,tuple(ks))

def concretize(ks, big):
    rl=[]
    for x in ks:
        if x=='END': continue
        if x[0] in ('L','W'): rl.append((x[1], big+x[2]+ (0 if (big+x[2])%4==x[2] else 0)))
        else: rl.append(x)
    return rl

def mk(rl, hr, ho, st, lo_extra=0):
    s=Sim(); L=[];R=[]
    pos=0
    for i,(b,n) in enumerate(rl):
        if i<hr: L.append([b,n]); pos+=n
        elif i>hr: R.append([b,n])
        else:
            if ho>0: L.append([b,ho])
            s.h=b^(ho&1)
            if n-ho-1>0: R.append([s.h^1,n-ho-1])
            pos+=ho
    s.L=L; s.R=R[::-1]; s.st=st; s.pos=pos; s.lo=0; s.hi=sum(n for _,n in rl)-1
    return s

def segment(ks, mode, big, maxmoves=100000):
    rl=concretize(ks,big)
    if mode=='TRIP':
        s=mk(rl,0,0,0)
    elif mode=='RET':
        w=wall_index(rl)
        s=mk(rl,w,OFF,0); s.st=1 if s.h==0 else 2
        if s.R: s.R[-1][0]^=1   # the sweep from the far right has flipped the rest of the wall
    else:
        _,prel,st=mode; a=rl[0][1]+prel; i=0
        while a>=rl[i][1]: a-=rl[i][1]; i+=1
        s=mk(rl,i,a,st)
    r00=rl[0][1]; mind=0
    for mv in range(maxmoves):
        if s.st in (0,1) and s.h==1 and all(x[0]==0 and x[1]==1 for x in s.L): return ('BAD',None,None,None)
        if not s.step(): return ('HALT',None,None,None)
        rr=bruns(s)
        # r0 as measured from left end: length of first run
        if s.at_left(): return ('TRIP',rr,rr[0][1]-r00,mind)
        w=wall_index(rr)
        if w is not None and s.st in (0,1,4):
            wl=sum(n for _,n in rr[:w])+s.lo
            if s.pos>=wl+OFF+6: return ('EXIT',rr,rr[0][1]-r00,mind)
    return ('LOOP',None,None,None)

def seg_abs(key, mode):
    res=[]
    for big in BIGS:
        ev,rr,dr,md=segment(key[1],mode,big)
        if ev in ('TRIP','EXIT'): res.append((ev,key_of(rr,ev),dr,md))
        else: res.append((ev,))
    if res[0]!=res[1]: return ('INCONSISTENT',res)
    return res[0]

if __name__=='__main__':
    # initial abstract state from the real run at a trip start
    ntrip=int(sys.argv[1]) if len(sys.argv)>1 else 20000
    s=Sim(); s.st=3; t=0
    while True:
        if s.at_left():
            t+=1
            if t==ntrip: break
        s.step()
    rr=bruns(s); print('real trip',t,rr[:8])
    k0=key_of(rr,'TRIP'); print(k0)
    from collections import deque
    edges={}; dq=deque([k0]); seen={k0}
    while dq:
        k=dq.popleft()
        if k[0]=='TRIP': outs=[seg_abs(k,'TRIP')]
        else: outs=[seg_abs(k,'RET')]   # adversary: return by sweep (or never)
        edges[k]=outs
        for o in outs:
            if o[0] in ('TRIP','EXIT'):
                if o[1] not in seen: seen.add(o[1]); dq.append(o[1])
            else: print('EVENT',o, 'from',k)
        if len(seen)>5000: print('too many'); break
    print(len(seen),'states')
    for k,v in list(edges.items())[:60]: print(k,'->',v)

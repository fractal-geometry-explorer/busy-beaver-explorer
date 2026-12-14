# DeepMind's macro stepper gstep for this machine (cryptids, StackReduction/M_1RBHHH_1LC0RF_1RF0LD_0LE1LC_0RC0LC_1RB0RA.lean,
# proved sound there), ported to Python. Lists are head-first; an item (a, m) is 0^(a+1) 1^(m+1) read away from the head.
# gstep returns None exactly at the halting doorway (right head (0, m) with m >= 2).
def push01(G):
    if not G: return [(0,0)]
    a,m=G[0]
    return [(0,m+1)]+G[1:] if a==0 else [(0,0),(a-1,m)]+G[1:]
def p01(G):
    if not G: return [(0,0)]
    a,m=G[0]
    if a<=1: return [(0,m+1)]+G[1:]
    return [(0,0),(a-2,m)]+G[1:]
def pa1(s,G):
    if not G: return [(s,1)]
    a,m=G[0]
    return [(s,1)]+G if a==0 else [(s,1),(a-1,m)]+G[1:]
def bump(G): return [(G[0][0]+1,G[0][1])]+G[1:] if G else []
def ones_D(n,gL,GR):
    while n>=2: GR=[(0,0)]+GR; n-=2
    return ('MD',gL,GR) if n==0 else ('MA',push01(gL),GR)
def gAM(gL,GR):
    if not GR: return ('MD',gL,[(0,0)])
    d,w=GR[0]; R=GR[1:]
    if d==0:
        if w==0: return ('MF',[(0,0)]+gL,R)
        if w==1: return ('MA',[(1,0)]+gL,R)
        return None
    if d==1: return ('MD',gL,[(0,w+1)]+R)
    return ('MD',gL,[(0,0),(d-2,w)]+R)
def gstep(mode,gL,GR):
    if mode in ('MA','MF'): return gAM(gL,GR)
    if gL and gL[0]==(0,0):
        if len(gL)==1: return ones_D(1,[],[(0,0)]+GR)
        a2,m2=gL[1]
        if a2==0: return ones_D(m2+2,gL[2:],[(0,0)]+GR)
        return ones_D(1,[(a2-1,m2)]+gL[2:],[(0,0)]+GR)
    if gL and gL[0][0]==0:
        return ones_D(gL[0][1]-1,gL[1:],bump(bump(bump(GR))))
    if not GR: return ('MA',p01(gL),[(0,0)])
    d,w=GR[0]; R=GR[1:]
    if d==0:
        if w==0: return ('MF',pa1(0,gL),R)
        if w==1: return ('MA',pa1(1,gL),R)
        return None
    if d==1: return ('MA',p01(gL),[(0,w+1)]+R)
    return ('MA',p01(gL),[(0,0),(d-2,w)]+R)
def enc(G):
    out=[]
    for a,m in G: out+=[0]*(a+1)+[1]*(m+1)
    return out
START=('MA',[(0,0)],[(0,0),(1,0)])

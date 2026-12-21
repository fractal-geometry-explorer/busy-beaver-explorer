"""Macro simulator of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA on group tapes.
Frames: CS = carry start  <GL gs blank, 001 Y, B>,  RA = return arrival <010 GL gs blank, Y, C>.
CS -> RA by the proved group pass (core); RA -> CS ('end transition') and the overflow by local symbolic runs."""
import sys; sys.path.insert(0,'/home/user/busy-beaver-explorer/tools/py')
import bbtools.symtm as S
S.MAX_CARRY=10
from bbtools.symtm import Config, Rep, Ctx, Blank, canon, run as srun, TouchContext, NeedSplit, Halted
from bbtools.machine import Machine
M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
m=Machine.parse(M)
from gm import groups as parse_groups

def isPass(g): p,q=g; return p>=1 and q>=2 and q%3!=1
def Rs(g):
    p,q=g
    if q%3==0: return [(2,1)]*(q//3-1)+[(2,p+1)]
    return [(2,1)]*(q//3)+[(2,p)]
def MRs(g,P):
    p,q=g
    if q%3==0: return [(2,1)]*(q//3-1)+[(P,p+3)]
    return [(2,1)]*(q//3)+[(P,p+2)]
def cvtok(g):
    p,q=g
    t=[0,1]*p
    if q%3==0: t+= [0,1,0,0,1,0]*(q//3)
    else: t+=[0]+[0,1,0,0,1,0]*(q//3)+[0,1,0]
    return t
def core(gs):
    """CS -> RA. returns ('ok', gs', pre) or ('overflow', pre, rest) or ('stuck',...)"""
    i=0
    while i<len(gs) and isPass(gs[i]): i+=1
    pre,rest=gs[:i],gs[i:]
    if not rest: kind=('E',1,[])
    else:
        p,q=rest[0]
        if p>=2 and q==1: kind=('E',p+1,rest[1:])
        elif p>=2 and q>=4 and q%3==1: kind=('C',[(2,1)]*((q-4)//3)+[(p+1,3)]+rest[1:])
        elif p==1 and q%3==1 and len(rest)==1: return ('overflow',pre,rest[0])
        else: return ('stuck',pre,rest)
    if kind[0]=='C':
        return ('ok',[x for g in pre for x in Rs(g)]+kind[1],pre)
    _,P,r=kind
    if not pre: return ('Eend',P,r)   # E-turn meeting Y directly: needs local solve
    out=[x for g in pre[:-1] for x in Rs(g)]+MRs(pre[-1],P)+r
    return ('ok',out,pre)

def gcells(gs_reading):
    return [int(c) for g in gs_reading for c in '01'*g[0]+'11'*g[1]]

def cs_stop(c, base):
    if c.state!=1 or c.steps.is_zero(): return False
    if len(c.left)<1 or not all(isinstance(x,int) for x in c.left[1:]): return False
    r=c.right
    if not (len(r)>=3 and all(isinstance(x,int) for x in r[:3]) and r[:3]==[0,0,1]):
        r=canon(list(r))
        if not (len(r)>=3 and all(isinstance(x,int) for x in r[:3]) and r[:3]==[0,0,1]): return False
    cells=''.join(map(str,c.left[1:]))
    if cells=='': return True
    if isinstance(c.left[0],Blank): cells=cells.lstrip('0')
    if len(cells)%2: cells='0'+cells
    if not cells.startswith('01'): return False
    g=parse_groups(cells)
    return g is not None and all(p>=1 and q>=1 for p,q in g)

def local(leftcells_reading, state, right, ctxleft=True, maxm=200000):
    """run from <L leftcells state> right> until a CS frame. returns (newgroups_nearestfirst, Y tokens, steps)"""
    left=[Ctx('L') if ctxleft else Blank()]+leftcells_reading
    c=Config(left, state, list(right))
    srun(m,c,lambda c: cs_stop(c,None),max_moves=maxm,rotate=True)
    cells=''.join(map(str,c.left[1:]))
    if not ctxleft:
        cells=cells.lstrip('0')
        if len(cells)%2: cells='0'+cells
    g=parse_groups(cells) if cells else []
    r=canon(list(c.right))
    return list(reversed(g)), r[3:], c.steps

def end_transition(gs, Y, w=2):
    while True:
        win=gs[:w]; full = w>=len(gs)
        cells=[0,1,0] if False else []
        reading=gcells(list(reversed(win)))+[0,1,0]
        try:
            ng,Y2,st=local(reading, 2, Y, ctxleft=not full)
            return ng+gs[len(win):], Y2, st
        except TouchContext as e:
            if str(e)=='L' and not full: w*=2; continue
            raise

def overflow(pre, g, Y):
    # carry converted pre: right = Cv(pre[-1]) ... Cv(pre[0]) Y
    R=list(Y)
    for x in pre: R=cvtok(x)+R
    reading=gcells([g])
    ng,Y2,st=local(reading,1,[0,0,1]+R,ctxleft=False)
    return ng,Y2,st

def ystr(Y):
    out=[]
    for x in Y:
        if isinstance(x,int): out.append(str(x))
        elif isinstance(x,Rep): out.append('(%s)^%s'%(''.join(map(str,x.word)),x.n))
        elif isinstance(x,Blank): out.append('_')
        else: out.append('?')
    return ''.join(out)

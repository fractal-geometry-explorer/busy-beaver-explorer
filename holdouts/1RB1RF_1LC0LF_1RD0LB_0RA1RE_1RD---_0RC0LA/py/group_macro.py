"""Macro simulator of 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA on group tapes, checked against the run.

Frames: CS (carry start) = <GL gs blank, 001 Y, B> and RA (return arrival) = <010 GL gs blank, Y, C>, where gs are
the groups p.q = (01)^p (11)^q nearest first and Y is what lies right of the groups (blank in normal running, the
converted old tape during an overflow excursion).  CS -> RA is the group pass proved in lean/Pass.lean
(`core` below); RA -> CS (the end transition) and the overflow are run cell by cell by the symbolic simulator
bbtools.symtm on a window of groups next to Y, so they are simulated, not proved.

usage: gcc -O2 -o /tmp/tmrun tools/c/tmrun.c
       python3 group_macro.py N0 NMAX K
starts from the first B-right frame at or after step N0, runs K macro passes and compares every normal frame
(Y blank or (01)^k blank) with the B-right frames of the real run up to NMAX.
  python3 group_macro.py 80000 300000 300             # the overflow at 87,826: 114 of 114 frames
  python3 group_macro.py 874000000 1200000000 7000    # the overflow at 874,896,317: 819 of 819 (80 s)
"""
import os, subprocess, sys, time
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bbtools.symtm as S
S.MAX_CARRY=10
from bbtools.symtm import Config, Rep, Ctx, Blank, canon, run as srun, TouchContext, NeedSplit, Halted
from bbtools.machine import Machine
from group_pass import groups as parse_groups, cells_of, fmt
M='1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA'
m=Machine.parse(M)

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

def frame_from_tmrun_line(cells):
    g=parse_groups(cells)  # reading order, last is end
    e=g[-1][0]; gs=list(reversed(g[:-1]))
    return e,gs
def cs_from_bright(e,gs):
    Y=[Blank()] if e==1 else [0,1]*(e-1)+[Blank()]
    return gs,Y
def is_normal(Y):
    s=ystr(Y)
    return s=='_' or (s.endswith('_') and set(s[:-1])<=set('01') and s[:-1]==('01'*(len(s[:-1])//2)))
def run_macro(gs,Y,K,verbose=False):
    t0=time.time(); hist=[]
    for k in range(K):
        r=core(gs)
        if r[0]=='ok':
            gs=r[1]
            gs,Y,st=end_transition(gs,Y)
        elif r[0]=='overflow':
            _,pre,g=r
            ng,Y,st=overflow(pre,g,Y)
            gs=ng
            if verbose: print('OVERFLOW at pass',k,'->',fmt(list(reversed(gs))),ystr(Y)[:80])
        elif r[0]=='Eend':
            _,P,rr=r
            # E-turn adjacent to Y: local solve from <L (01)^P 111 E> Y>
            reading=gcells(list(reversed(rr[:2])))+[0,1]*P+[1,1,1]
            ng,Y,st=local(reading,4,Y,ctxleft=len(rr)>2)
            gs=ng+rr[2:]
        else:
            print('STUCK',k,r); break
        hist.append((list(gs),ystr(Y)))
    return gs,Y,hist

def main():
    N0=int(float(sys.argv[1])); NMAX=str(int(float(sys.argv[2]))); K=int(sys.argv[3])
    p=subprocess.Popen(['/tmp/tmrun',M,NMAX,'at','B','R','1000000000'],stdout=subprocess.PIPE,text=True)
    real=[]
    for line in p.stdout:
        if line[:1].isdigit():
            n=int(line.split()[0])
            if n>=N0: real.append((n,frame_from_tmrun_line(cells_of(line))))
    e,gs=real[0][1]
    gs,Y=cs_from_bright(e,gs)
    t0=time.time()
    _,_,hist=run_macro(gs,Y,K,verbose=True)
    mac=[]
    for g,y in hist:
        if y=='_': mac.append((1,tuple(g)))
        elif y.endswith('_') and y[:-1]=='01'*(len(y[:-1])//2): mac.append((len(y[:-1])//2+1,tuple(g)))
    rl=[(fe,tuple(fg)) for n,(fe,fg) in real[1:]]
    # every real frame must appear among the macro's normal frames, in order; the macro may show a frame the real
    # run's B-right moments skip (the first normal frame after an excursion comes one pass early)
    j=0; matched=0; extra=0; miss=None
    for n,fr in zip([x[0] for x in real[1:]],rl):
        while j<len(mac) and mac[j]!=fr and (len(mac)-j)>0:
            j+=1; extra+=1
            if extra>10*len(rl): break
        if j>=len(mac): miss=n; break
        matched+=1; j+=1
    print('%d macro passes in %.0f s; %d normal macro frames; the real run has %d B-right frames from step %d to %s;'
          ' %d of them appear in order among the macro frames (%d macro frames skipped)'
          % (K,time.time()-t0,len(mac),len(rl),real[1][0],NMAX,matched,extra))
    if miss: print('real frame at step',miss,'not reached by the macro run (raise K)')

if __name__=='__main__':
    main()

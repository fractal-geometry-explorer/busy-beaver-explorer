import random, collections, sys
from rules import *
# P scan lemmas in src frame, as (lpushX, stateX, onR, prefX(rwordsX), lpushY, stateY, onRY, rwordsY)
def cfg(lbase,lpush,q,onR,rwords,rbase):
    L=list(lbase)
    for w in lpush: L=list(w)+L
    R=[x for w in rwords for x in w]+list(rbase)
    tape=[0]*(2*C); c=C+60-(len(R)-len(rbase))
    for i,x in enumerate(R): tape[c+i]=x
    for i,x in enumerate(L): tape[c-1-i]=x
    return tape,(c if onR else c-1),q
SC={
 'scanR': lambda n:(([],'A',True,[[0,1],[1,1]*n]), ([[1,0]*n],'A',True,[[0,1]])),
 'scanB': lambda n:(([[0,1]*n],'B',False,[]), ([],'B',False,[[1,1]*n])),
 'scanC': lambda n:(([[1,0]*n],'C',False,[]), ([],'C',False,[[1,1]*n])),
 'scanPair': lambda n:(([],'A',True,[[0,1],[0,1,0,1]*n]), ([[1,1,0,1]*n],'A',True,[[0,1]])),
 'ones': lambda n:(([],'A',True,[[1]*n]), ([[1]*n],'A',True,[])),
 'ones2_1': lambda n:(([],'A',True,[[1],[1,1]*n]), ([[1,1]*n],'A',True,[[1]])),
}
def test(name, M, optX, optY, T=30):
    for t in range(T):
        n=random.randint(0,8); lb=rb(60); rbs=rb(60)
        (lx,qx,ox,rx),(ly,qy,oy,ry)=SC[name](n)
        X=cfg(lb,lx,qx,ox,rx,rbs); Y=cfg(lb,ly,qy,oy,ry,rbs)
        if M is PSRC:
            f,s=run_match(M,X,{'y':Y},maxs=5000)
        else:
            f,s=run_match(M,Oopt(*X[:2],optX),{'y':Oopt(*Y[:2],optY)},maxs=5000)
        if 'y' not in f: return False
    return True
random.seed(5)
for name in SC:
    print(name,'P:',test(name,PSRC,None,None))
    good=[(ox,oy) for ox in OPTS for oy in OPTS if test(name,OSRC,ox,oy,T=6)]
    good=[g for g in good if test(name,OSRC,*g,T=40)]
    print('   O:',good[:12], len(good))

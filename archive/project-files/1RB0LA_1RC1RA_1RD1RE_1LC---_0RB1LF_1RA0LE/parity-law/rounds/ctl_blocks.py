from explore import *
import sys
def mkauto(trans, acc=None):
    # trans: dict (state,bit)->state with string states; state 'Z' start
    names=['Z']+sorted(({s for (s,_) in trans}|set(trans.values()))-{'Z'})
    ix={n:i for i,n in enumerate(names)}
    inward={(ix[s],x):ix[t] for (s,x),t in trans.items()}
    a=Auto(inward,[0]); 
    return a,names
def left_dfa(okblock):
    T={('Z',0):'Z',('Z',1):'b1'}
    for c in range(4):
        T[('b%d'%c if c else 'b0',1)]='b%d'%((c+1)%4)
    for c in range(4):
        if okblock(c): T[('b%d'%c,0)]='S'
    T[('S',1)]='b1'; T[('S',0)]='Z'
    return T
def right_dfa(okgap, okk):
    # inward from far right. chain states: c1/c0 = after a 1 with k parity; d = after the single 0 inside chain
    T={('Z',0):'Z',('Z',1):'k1'}
    for p in (0,1):
        T[('k%d'%p,0)]='d%d'%p          # 0 after a 1: either inside chain or start of gap
        T[('d%d'%p,1)]='k%d'%(1-p)      # chain continues
        if okk(p):
            T[('d%d'%p,0)]='g2'         # gap now has 2 zeros
    for c in range(4):
        T[('g%d'%c,0)]='g%d'%((c+1)%4)
        if okgap(c): T[('g%d'%c,1)]='k1'
    for p in (0,1): T[('k%d'%p,1)]='kk'
    return T
TL=left_dfa(lambda c: c==2)
TR=right_dfa(lambda c: c==2, lambda p: p==1)
AL,nl=mkauto(TL); AR,nr=mkauto(TR)
S,h=explore(AL,AR,start=0,limit=200000)
print(len(S),len(h))
for a,x in h[:3]:
    p=path(S,a)
    print('fail',x,'path len',len(p))
    for s in p[-40:]: print('  ',"ABCDEF"[s[0]],nl[s[1]],nr[s[2]])

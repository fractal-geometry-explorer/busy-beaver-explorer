from sim import T
P={'0':'00','1':'01','2':'10','3':'11'}
def call(U,s,maxsteps=10**6):
    """U: pair word, last char nearest boundary. Head enters cell -1 (rightmost cell of U) in state s.
    Returns (state on exit to cell 0, new U, min cell, steps)."""
    w=''.join(P[c] for c in U); n=len(w)
    tape={i-n:int(c) for i,c in enumerate(w)}
    p=-1; t=0; mn=-1
    while t<maxsteps:
        if p>=0: break
        r=tape.get(p,0); tr=T[(s,r)]
        if tr is None: return ('HALT',None,mn,t)
        tape[p]=tr[0]; p+=tr[1]; s=tr[2]; t+=1; mn=min(mn,p)
    else: return ('TO',None,mn,t)
    lo=min(min(tape),-n); lo-= (lo%2)  # align
    lo=-((-lo+1)//2*2)
    w2=''.join(str(tape.get(q,0)) for q in range(lo,0))
    inv={v:k for k,v in P.items()}
    return (s,''.join(inv[w2[j:j+2]] for j in range(0,len(w2),2)),mn,t)
if __name__=='__main__':
    import itertools,random
    from collections import Counter
    C=Counter(); ex={}
    for n in range(1,9):
        for U in itertools.product('0123',repeat=n):
            U='0'*0+''.join(U)
            if U[0]=='0' and n>1: continue
            if U[-1] not in '02': continue
            r=call(U,'C',10**5)
            C[r[0]]+=1
            ex.setdefault(r[0],[]).append(U)
    print(C)
    for k,v in ex.items(): print(k, sorted(v,key=len)[:30])

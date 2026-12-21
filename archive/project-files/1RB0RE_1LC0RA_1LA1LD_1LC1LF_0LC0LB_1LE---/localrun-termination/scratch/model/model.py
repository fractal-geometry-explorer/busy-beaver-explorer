"""Block-level model of events: local rules, recursive rules, fallback to the TM for the rest."""
from evf import F as TMF
from collections import Counter
def norm(r):
    if isinstance(r,tuple) and len(r)==3 and isinstance(r[2],list):
        Y=list(r[2])
        while Y and Y[-1]==0: Y.pop()
        return (r[0],r[1],Y)
    return r
S='ABCDEF'
CALLS=Counter(); FALLBACK=Counter()
def tm(q,t,l,Y):
    r,_,_=TMF(S.index(q),t,l,list(Y))
    return r if r=='HALT' else (r if isinstance(r,tuple) else ('?',r))
def push(q,l,P,Y): return (q,l,list(P)+list(Y))
def M(q,t,l,Y):
    CALLS[(q,t,l if l<9 else 9)]+=1
    if q=='F' or (q=='D' and t==2): return 'HALT'
    if q=='C': return (q if t==1 else 'E', l+2 if t==1 else l+3, list(Y))
    if q=='D': return ('E',l+2,list(Y))
    if q=='E' and t==1: return push('C',2,[l-1],Y)
    if q=='E' and t==2 and l>=7: return push('D',3,[1,1,1,l-7],Y)
    if q=='A' and t==1 and l>=2: return push('A',3,[l-2],Y)
    if q=='A' and t==2: return push('A',3,[0],Y) if l==1 else push('C',4,[l-2],Y)
    if q=='B' and t==1 and l>=6: return push('D',3,[1,1,l-6],Y)
    if q=='B' and t==2 and l>=3: return push('A',3,[1,l-3],Y)
    if q=='B' and t==2 and l in (1,2) and Y and Y[0]>=1:
        return chain(M('B',2,Y[0],Y[1:]), l)
    if q=='B' and t==1 and l==2 and Y and Y[0]>=1:
        return chain(M('B',2,Y[0],Y[1:]), 1)
    if q=='B' and t==2 and l==0:
        return ('C', 4+(Y[0] if Y else 0), list(Y[1:]))
    if q=='B' and t in (1,2) and l in ((2,) if t==1 else (1,2)) and (not Y or Y[0]==0):
        return chain(M('B',2,0,Y[1:]), l if t==2 else 1)
    if q=='A' and t==1 and l==1 and Y and Y[0]>=1:
        return glueA(M('B',2,Y[0],Y[1:]))
    if q=='E' and t==2 and l==5:
        return glueCD(M('A',1,1,[1,1]+list(Y)))
    FALLBACK[(q,t,l,Y[0] if Y else None)]+=1
    return tm(q,t,l,Y)
def glueCD(r):
    if not isinstance(r,tuple) or r[0]=='?': return r
    q,l,Y=r
    if q=='C': return ('D',l+1,Y)
    if q=='D': return ('F',l+1,Y)
    FALLBACK[('glueCD',q)]+=1; return ('?','glueCD',q)
def glueA(r):
    if not isinstance(r,tuple) or r[0]=='?': return r
    q,l,Y=r
    if q=='C': return ('D',l+1,Y)
    if q=='D': return ('F',l+1,Y)
    if q=='E': return ('B',1,[l-1]+Y)
    if q=='A': return ('C',2,[l-2]+Y) if l>=2 else ('A',2,Y)
    if q=='F': return 'HALT'
    FALLBACK[('glueA',q)]+=1; return ('?','glueA',q)
def chain(r,t):
    if not isinstance(r,tuple) or r[0]=='?': return r
    q,l,Y=r
    return M(q,t,l,Y)
if __name__=='__main__':
    import itertools
    bad=0;n=0
    for k in range(0,7):
        for T in itertools.product(range(0,6),repeat=k):
            T=list(T)
            if T and T[-1]==0: continue
            a=norm(M('B',2,2,T)); b=norm(tm('B',2,2,T)); n+=1
            if a!=b:
                bad+=1
                if bad<4: print('mismatch',T,a,b)
    print('checked',n,'bad',bad)
    print('calls',sorted(CALLS.items()))
    print('fallback',sorted(Counter({k[:3]:v for k,v in FALLBACK.items()}).items()))
    fb=Counter()
    for k,v in FALLBACK.items(): fb[k[:3]]+=v
    print(sorted(fb.items()))

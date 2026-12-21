"""Fast phiG on tails (mirror of lean/MapG.lean + ModelRun.lean), for M large.
step(T, m): m = (M-5)%3 ; returns 'H' or (T', a, b) meaning with k = 5+4*((M-5)//3): M' = a*k + b."""
import sys
sys.setrecursionlimit(100000)
def lead1(T):
    j=0
    while j<len(T) and T[j]==1: j+=1
    return j, list(T[j:])
def trim(T):
    T=list(T)
    while T and T[-1]==0: T.pop()
    return T
class Fall(Exception): pass
def M(q,t,l,Y):
    if q=='F' or (q=='D' and t==2): return 'H'
    if q=='C': return (q if t==1 else 'E', l+2 if t==1 else l+3, Y)
    if q=='D': return ('E',l+2,Y)
    if q=='E' and t==1: return ('C',2,[l-1]+Y)
    if q=='E' and t==2 and l>=7: return ('D',3,[1,1,1,l-7]+Y)
    if q=='A' and t==1 and l>=2: return ('A',3,[l-2]+Y)
    if q=='A' and t==2: return ('A',3,[0]+Y) if l==1 else ('C',4,[l-2]+Y)
    if q=='B' and t==1 and l>=6: return ('D',3,[1,1,l-6]+Y)
    if q=='B' and t==2 and l>=3: return ('A',3,[1,l-3]+Y)
    if q=='B' and t==2 and l==0: return ('C',4+(Y[0] if Y else 0),Y[1:])
    if q=='B' and ((t==2 and l in (1,2)) or (t==1 and l==2)):
        y0=Y[0] if Y else 0
        r=M('B',2,y0,Y[1:])
        if r=='H': return r
        return M(r[0], l if t==2 else 1, r[1], r[2])
    if q=='A' and t==1 and l==1 and Y and Y[0]>=1:
        return glueA(M('B',2,Y[0],Y[1:]))
    if q=='E' and t==2 and l==5:
        return glueCD(M('A',1,1,[1,1]+Y))
    raise Fall((q,t,l,Y[:3]))
def glueCD(r):
    if r=='H': return r
    q,l,Y=r
    if q=='C': return ('D',l+1,Y)
    if q=='D': return ('F',l+1,Y)
    raise Fall(('glueCD',q))
def glueA(r):
    if r=='H': return r
    q,l,Y=r
    if q=='C': return ('D',l+1,Y)
    if q=='D': return ('F',l+1,Y)
    if q=='E': return ('B',1,[l-1]+Y)
    if q=='A': return ('C',2,[l-2]+Y) if l>=2 else ('A',2,Y)
    if q=='F': return 'H'
    raise Fall(('glueA',q))
def localEnd(T):
    r=M('B',2,2,list(T))
    for _ in range(3):
        if r=='H': return 'H'
        r=M(r[0],1,r[1],r[2])
    if r=='H': return 'H'
    q,l,Y=r
    assert q=='C' and l>=1, r
    return (trim(Y), 2, -6+4+l-1)   # 2*(k-3)+4+(l-1)
def end2(T):
    j,r=lead1(T)
    if r in ([],[0]):
        if j==0: return ([6],2,3)
        return ([2*j+6],2,3)
    if r[0]==0: return ([2*j+6+r[1]]+r[2:] if len(r)>1 else [2*j+6],2,3)
    if r[0]==2 and len(r)>1 and r[1]>=3: return ([2*j+6,1,1,r[1]-3]+r[2:],2,3)
    if r==[2]:
        return ([4,1,1,1],2,1) if j==0 else ([2*j+2,6],2,3)
    if r[0]>=3: return ([1]*(j+2)+[r[0]-3]+r[1:],2,7)
    return localEnd(T)
def dend(m,T):
    """returns 'H' or (T', A, B) with k' = k + A0 ... we return M' as (2, const + 2*dk)."""
    T=list(T); dk=0
    while m==1 and T:
        u=T.pop(0); dk+=1+4*(u//3); m=u%3
    if m==0:
        if not T: return ([],2,7+2*dk)
        return (trim(T[1:]),2,7+T[0]+2*dk)
    if m==1: return ([],2,9+2*dk)
    r=end2(T)
    if r=='H': return 'H'
    return (trim(r[0]), 2, r[2]+2*dk)
def step(M_,T):
    """exact phiG for M>=5 (assuming k>=5): returns 'H' or (M',T')"""
    k=5+4*((M_-5)//3); m=(M_-5)%3
    r=dend(m,T)
    if r=='H': return 'H'
    T2,a,b=r
    M2=a*k+b
    # normalise: Lean phiG returns ps M' (trim T'); leading block... keep as is
    return (M2,tuple(T2))

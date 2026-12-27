# The seven call rules of lean/Recursion.lean (Ret) as a function on bit lists, nearest cell first; full(Z) gives the exit,
# the new left tape and the tree of rules used. Checked against the machine: python3 calls.py check
import sys
sys.setrecursionlimit(100000)
# L: list of bits, L[0] nearest the call cell. returns (exit, L', tree)
def ret(L,i=0,depth=0):
    # returns (e, newprefix list, j) meaning L[i:] -> newprefix + L[j:]
    g=lambda k: L[i+k] if i+k<len(L) else 0
    # zig: maximal n+1 copies of 0101
    n=0
    while g(4*n)==0 and g(4*n+1)==1 and g(4*n+2)==0 and g(4*n+3)==1: n+=1
    if n>=1:
        e,P,j,t=ret(L,i+4*n,depth+1)
        if e=='f':
            # f exit with zig: result rep(n+1)[1010] Y  (Lean: zig for any e)
            pass
        return 'b',[1,0,1,0]*n+P,j,('Z%d'%n,t)
    a,b,c,d=g(0),g(1),g(2),g(3)
    if a==1 and b==0: return 'b',[1,0,1],i+2,'t1'
    if a==0 and b==0: return 'b',[1,1,0],i+2,'t2'
    if (a,b,c,d)==(0,1,0,0): return 'b',[1,0,1,0,1],i+4,'t4'
    if a==1 and b==1:
        e,P,j,t=ret(L,i+2,depth+1); return 'b',[1,0]+P,j,('O',t)
    if (a,b,c)==(0,1,1):
        e1,P1,j1,t1=ret(L,i+3,depth+1)
        X2=P1+L[j1:]
        if e1=='b':
            assert X2[0]==1
            # Z = X2[1:]
            e2,P2,j2,t2=ret(X2,1)
            Y=P2+X2[j2:]
            e3,P3,j3,t3=ret([0]+Y,0)
            V=P3+([0]+Y)[j3:]
            return 'f',[0]+V,len(L),('P',t1,t2,t3)   # whole rest materialised
        else:
            e2,P2,j2,t2=ret(X2,0)
            V=P2+X2[j2:]
            return 'b',[1,0]+V,len(L),("P'",t1,t2)
    raise Exception('no rule %s at %d'%((a,b,c,d),i))
def full(L):
    e,P,j,t=ret(L,0); return e,P+L[j:],t

def blocks(Z):
    out=[];n=1
    for a,b in zip(Z,Z[1:]):
        if a==b: out.append(n);n=1
        else: n+=1
    out.append(n);return out
def build(first,bl):
    Z=[first]
    for i,l in enumerate(bl):
        if i: Z.append(Z[-1])
        for _ in range(l-1): Z.append(1-Z[-1])
    return Z
def shape(t):
    if isinstance(t,str): return t
    if t[0].startswith('Z'): return ('Z',shape(t[1]))
    return (t[0],)+tuple(shape(x) for x in t[1:])
def check(visits=300):
    T={'A':('1RB',None),'B':('1LC','0RF'),'C':('1RF','0LD'),'D':('0LE','1LC'),'E':('0RC','0LC'),'F':('1RB','0RA')}
    tape={};p=0;s='A';ends=[];hi=0
    while len(ends)<visits:
        r=tape.get(p,0);t=T[s][r];tape[p]=int(t[0]);p+=1 if t[1]=='R' else -1;s=t[2];hi=max(hi,p)
        if s=='B' and p==hi and all(tape.get(q,0)==0 for q in range(p,p+3)):
            lo=min(tape);ends.append([tape.get(q,0) for q in range(p-2,lo-1,-1)])
    Z=[]
    for k,E in enumerate(ends):
        n=max(len(Z),len(E))
        assert (Z+[0]*n)[:n]==(E+[0]*n)[:n],k
        Z=[0]+full(Z)[1]
    print('the call rules agree with the machine at',visits,'visits of the right end')
def mod4(trips=3000,seed=1):
    import random
    random.seed(seed);Z=[];same=diff=0
    for trip in range(trips):
        e,Y,t=full(Z)
        if trip>200 and trip%7==0:
            bl=blocks(Z)
            for _ in range(3):
                bl2=[l+4*random.randint(0,3) if (l>=10 and i<len(bl)-1) else l for i,l in enumerate(bl)]
                e2,Y2,t2=full(build(Z[0],bl2))
                if e2==e and shape(t2)==shape(t): same+=1
                else: diff+=1
        Z=[0]+Y
    print('blocks of 10 or more cells lengthened by multiples of 4: same calls',same,'different',diff)
if __name__=='__main__':
    import sys
    {'check':check,'mod4':mod4}[sys.argv[1]]()

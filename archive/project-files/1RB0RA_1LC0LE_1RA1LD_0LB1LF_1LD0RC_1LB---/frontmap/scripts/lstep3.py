import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py')
import frontmap as F
Z=(0,0)
def isQ(L,j):
    return j+3<len(L) and L[j]==Z and L[j+1]==Z and L[j+2]==Z and L[j+3][0]==0 and L[j+3][1]>=1
def width(L,j): return 4 if isQ(L,j) else 1
def absorbs(L,j):
    """a carry into level j leaves it un-reset (tick, Q tick, or borrow)"""
    if j>=len(L): return None
    if isQ(L,j):
        if L[j+3][1]>=4: return True
        b=L[j+3][1]-2
        jn=j+4
    else:
        b=L[j][1]; jn=j+1
    if b>=2: return True
    if b==0: return False
    n=absorbs(L,jn)
    return None if n is None else (not n)
def l2resets(L):
    """does a carry into L2 reset it?"""
    n=absorbs(L,1)
    return n is not None and not n
def carry(L,j):
    """apply a carry into level j (list index); returns new list or None"""
    if j>=len(L): return None
    if isQ(L,j):
        m=L[j+3][1]
        if m>=4: return L[:j]+[(6,m-4)]+L[j+4:]
        L=L[:j]+[(4,m-2)]+L[j+4:]          # Q(m) is level (4, m-2) in another spelling
    a,b=L[j]
    if b>=2: return L[:j]+[(a+2,b-2)]+L[j+1:]
    n=absorbs(L,j+1)
    if n is None: return None
    if b==0:
        if n: new=(6,a-5) if a>=6 else None
        else: new=(2,a-2) if a>=2 else None
        if new is None: return None
        return carry(L[:j]+[new]+L[j+1:],j+1)
    # b==1
    if n: return carry(L[:j]+[(2,a)]+L[j+1:],j+1)
    # borrow
    if j+1>=len(L) or isQ(L,j+1): return None
    c,d=L[j+1]
    n2=absorbs(L,j+2)
    if n2 is None: return None
    if not n2: rep=[(0,c+d)]                 # the carry goes on resetting: no +1 here
    elif d==1: rep=[(0,c+2)]
    elif d==0:
        if c<2: return None
        rep=[Z,Z,Z,(0,c-1)]                  # Q(c-1), level (4, c-3) spelled 11 11 11 11 (100)^(c-1)
    else: return None
    M=L[:j]+[(a,0)]+rep+L[j+2:]
    return carry(M,j+1+len(rep))
def lstep3(ls):
    mode,par,y,L,tail=ls
    A,b=L[0]
    sh=1 if l2resets(L) else 0
    if b+sh>=2:
        m1,p1,y1,t=F.step(mode,par,y)
        return (m1,p1,y1,[(A+2*t,b-2*t)]+L[1:],tail)
    be=b+sh
    if be<-2 or (mode=='N' and be<-1): return None
    m1,p1,y1=F.front_shift(mode,par,y,2 if be>=0 else 0)
    c=F.LEVEL_C[('N',be)]+(2 if m1=='E' else 0)
    M=carry(L,1)
    if M is None: return None
    return (m1,p1,y1,[(c,A+b+1-sh-c)]+M[1:],tail)
def lbits(L,tail):
    s=''.join('110'*a+'11'+'100'*b for a,b in L)+'110'*tail[0]+tail[1]
    return s.rstrip('0')
def same(x,g):
    return x[:3]==tuple(g[:3]) and lbits(x[3],x[4])==lbits(g[3],g[4])

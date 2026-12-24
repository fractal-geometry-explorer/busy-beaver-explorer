"""The stalled form: jump ahead entry by entry. A snapshot is taken each time the head steps into the last long block
(cell X0 -> X0+1). Left of X0: counter, flag, blocks, inner counters. Right: the last block in excursion form, a fixed
prefix, a ternary run in the right part, padding."""
import sys,os,re,subprocess
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hybrid3 import HEAD,cval,comp,run,BIN
from verify2 import rundigits,OUT
from zonerec import urun
HD=re.compile(HEAD)
TOKV={'1001':'A','1000':'B','1011':'C'}
def decode(x):
    """x: tokens of a run then 1001 padding then '1'. returns hits i (>=1) or None"""
    toks=[x[i:i+4] for i in range(0,len(x)-len(x)%4,4)]
    L=[]
    for t in toks:
        if t not in TOKV: break
        L.append(TOKV[t])
    if not L: return None
    while len(L)>1 and L[-1]=='A': L.pop()
    r=0
    for d in reversed(L[1:]): r=3*r+'ABC'.index(d)
    for i in (3*r//2,3*r//2+1,3*r//2+2,(3*r+1)//2,(3*r+2)//2):
        if i>=1 and (2*i)//3==r and 'ACB'[i%3]==L[0]: return i
    return None
def x0_of(tape):
    t=tape.replace('^','')
    m=HD.match(t); runs=[z for z in re.finditer(r'(?:1101){12,}|(?:1001){12,}',t[m.end():])]
    return None
def entries(tape,state,x0,E,maxsteps=20000000000):
    out=run([BIN+'cross',tape,state,str(x0),str(E),str(maxsteps)])
    R=[]
    for l in out:
        p=l.split()
        if p[0]=='X': R.append((p[3].split('|')[0],p[3].split('|')[1],p[2]))
        else: return R,l
    return R,None
def split_left(left):
    m=HD.match(left)
    if not m: return None
    L,cnt,flag=m.groups()
    return L,len(cnt)//6,cval(cnt,flag),left[m.end():]
def head_of(L,k,C):
    digs=format(C>>1,'0%db'%k) if k else ''
    return L+''.join('110110' if d=='1' else '100110' for d in digs)+'111011101110'+('110' if C&1 else '100')
def analyse(R,Lp):
    """per entry: (L,k,C,rest,prefix,i,total tokens)"""
    A=[]
    for left,right,st in R:
        sl=split_left(left)
        if sl is None: return None
        i=decode(right[Lp:])
        if i is None: return None
        A.append(sl+(right[:Lp],i,(len(right)-Lp)//4,st,right[Lp+4*((len(right)-Lp)//4):]))
    return A
def find_lp(R,lo=0):
    for Lp in range(lo,len(R[-1][1])-40,2):
        A=analyse(R[-30:],Lp)
        if A and len(set(a[4] for a in A[::1]))<=27 and A[-1][5]>A[0][5] and all(urun(a[5])==R[-30+n][1][Lp:Lp+len(urun(a[5]))] for n,a in enumerate(A)) and re.fullmatch(r'(1001)*',R[-1][1][Lp+len(urun(A[-1][5])):Lp+4*A[-1][6]]): return Lp
    return None
def jump(tape,state,x0,log,E=120):
    """returns (tape,state,info). Advances through the stall to just before the binary counter overflows."""
    R,end=entries(tape,state,x0,E)
    if len(R)<E: return None,None,'stall ended while sampling: '+str(end)[:80]
    blk=re.match(r'(01)?((?:1001)+)',R[-1][1])
    Lp=find_lp(R,blk.end() if blk else 0)
    if Lp is None: return None,None,'no run found in the right part'
    A=analyse(R[-112:],Lp)
    if A is None: return None,None,'entries do not decode'
    for P in (1,2,3,4,6,8,9,12,18,24,27,36):
        if 3*P+1>len(A): break
        a,b,c=A[-1],A[-1-P],A[-1-2*P]
        if a[:2]==b[:2]==c[:2] and a[3]==b[3]==c[3] and a[4]==b[4]==c[4] and a[7]==b[7] and a[2]-b[2]==b[2]-c[2]>0 and a[5]-b[5]==b[5]-c[5]:
            dC=a[2]-b[2]; di=a[5]-b[5]; L,k,C,rest,pre,i,ntok,st,tl=a
            cap=2**(k+1)-1
            m=(cap-C)//dC-2
            if m<=0: return R[-1][0]+'^'+R[-1][1],st,dict(note='near the overflow',k=k,L=L,left=cap-C,P=P,dC=dC,di=di,i=i)
            C2=C+m*dC; i2=i+m*di; u=urun(i2)
            if len(u)//4>ntok-3: return None,None,'the run has used up the right part (%d digits, %d copies)'%(len(u)//4,ntok)
            t2=head_of(L,k,C2)+rest+'^'+pre+u+'1001'*(ntok-len(u)//4)+tl
            return t2,st,dict(note='jumped',k=k,L=L,left=cap-C2,P=P,dC=dC,di=di,i=i2,digits=len(u)//4,entries=m*P)
    return None,None,'no period found'

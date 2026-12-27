"""The trip map of 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA and an accelerated run built on it.

Between trips the tape is   W | 1010 g_0 ... g_(n-2) 111 01010   with the head on the last cell of W in state A
(it has just moved left). g_i is 1110 if bit i of the trip index k is 1, else 1111: the right part is a binary
counter (the "clock"), tick n has the 2^(n-1) trips k = 0 .. 2^(n-1)-1. A trip runs inside W and normally comes back in
state B; the clock then counts one up and sends the head back in state A.

W is given as the list of its blocks of ones (single zeros between). Read from the right, the blocks at odd
positions that are not a single 1 are separators; between separators the blocks form one binary counter: the blocks
at even positions are runs of ones (a block of 4e+1 cells is e one-bits), the single 1s between them are zero-bits.
A trip adds one to the rightmost counter. A counter that is all ones (one block) goes back to zero and the separator
on its left, a block of 4m+1 (m >= 1) or 4m+2 cells, passes 2^(m-1) resp. 2^m increments to the counter on its left.
trip_model is this rule written as the machine does it; cap/adv do many trips at once by arithmetic.

Everything here is tested against the machine (test_tripmap.py), not proved.
"""
import os,subprocess,sys
sys.setrecursionlimit(100000)
M='1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA'
BIN=os.environ.get('TRIPBIN',os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','c'))
def enc(B): return '0'.join('1'*b for b in B)
def dec(t): return [len(x) for x in t.strip('0').split('0')]

# ---- the rule, one trip, on words whose blocks are all 4m+1 (items m) ----
class LeftEnd(Exception): pass
def trip_model(W):
    """W: items (block 4m+1 -> m). One trip. Raises LeftEnd when the scan runs off the word."""
    n=len(W); i=0
    while True:
        j=n-2-2*i
        if j<1: raise LeftEnd
        if W[j]==0: break
        i+=1
    cur=W[:j-1]+[W[j-1]+1]+[0]*(2*W[j+1])
    for t in range(i,0,-1):
        v=W[n-1-(2*t-1)]; w=W[n-1-(2*t-2)]
        for _ in range(2**(v-1)-1): cur=trip_model(cur)
        cur=cur+[v]+[0]*(2*w+1)
    return cur

# ---- many trips at once, on block lists ----
def mult(v):
    if v%4==1 and v>=5: return 1<<((v-1)//4-1)
    if v%4==2: return 1<<((v-2)//4)
    return 1<<200
def wall(B):
    """index of the rightmost block the fast path may not cross (0: the whole word is covered)"""
    pos=len(B)
    while pos>0:
        j=pos-2
        while j>=0 and B[j]==1: j-=2
        for i in range(pos-1,max(j,-1),-1):
            if B[i]%4!=1 and i>0: return i
        if j<=0: return 0
        if B[j]%4 not in (1,2): return j
        if B[j]%4==2 and j==len(B)-2 and B[-1]==1: return j
        pos=j
    return 0
def split(B):
    j=len(B)-2
    while j>=0:
        if B[j]!=1: return B[:j],B[j],B[j+1:]
        j-=2
    return [],None,B
def bits(C): return '0'.join('1'*((e-1)//4) for e in C[0::2])
def topsplit(C):
    pre=[]
    if len(C)%2==0: pre=[C[0]]; C=C[1:]
    if not C: return pre,None,''
    ev=C[0::2]
    return pre,ev[0],''.join('0'+'1'*((e-1)//4) for e in ev[1:])
def unbits(s):
    out=[]
    for i,r in enumerate(s.split('0')):
        if i: out.append(1)
        out.append(4*len(r)+1)
    return out
def cap(B):
    """number of trips the rule covers before the scan reaches the first block of B"""
    if not B: return 0
    U,v,C=split(B)
    if v is None:
        pre,top,s=topsplit(C)
        return (1<<len(s))-1-int(s,2) if s else 0
    s=bits(C); wd=len(s); val=int(s,2) if s else 0
    return ((1<<wd)-1-val)+(((cap(U)//mult(v))<<wd) if U else 0)
def adv(B,t):
    """t trips, t <= cap(B)"""
    if t==0: return B
    U,v,C=split(B)
    if v is None:
        pre,top,s=topsplit(C)
        wd=len(s); val=int(s,2)+t; assert val<(1<<wd)
        s2=format(val,'0%db'%wd); lead=len(s2)-len(s2.lstrip('1'))
        if lead==wd: return pre+[top+4*wd]
        return pre+[top+4*lead,1]+unbits(s2[lead+1:])
    s=bits(C); wd=len(s); val=(int(s,2) if s else 0)+t
    car=val>>wd; val&=(1<<wd)-1
    U2=adv(U,car*mult(v)) if car else U
    return U2+[v]+unbits(format(val,'0%db'%wd) if wd else '')

# ---- the machine itself ----
def raw_trip(B,maxsteps=10**9):
    """one trip on the real machine, blank tape left of B and nothing right of it -> (status, steps, new blocks, state)"""
    t=enc(B)
    p=subprocess.run([os.path.join(BIN,'trip'),M,'A',str(maxsteps)],input='00'+t[:-1]+' '+t[-1]+'\n',capture_output=True,text=True).stdout.split()
    return p[0],int(p[1]),(dec(p[2]) if p[0]=='ok' else None),(p[3] if p[0]=='ok' else None)
def rightpart(n,k):
    return '1010'+''.join('1110' if (k>>i)&1 else '1111' for i in range(n-1))+'111'+'01010'
def unright(R):
    g=R[4:-8]; n=len(g)//4+1; k=sum(1<<i for i in range(n-1) if g[4*i+3]=='0')
    assert rightpart(n,k)==R
    return n,k
def resync(W,n,k,maxsteps):
    t=enc(W)
    return subprocess.run([os.path.join(BIN,'resync'),M,str(maxsteps)],input='%s A %s\n'%(t[:-1] or '-',t[-1]+rightpart(n,k)),capture_output=True,text=True).stdout.split()

def run(W,n,k,nmax,log=lambda s:None,rawmax=2*10**10,on_visit=None):
    """Follow the machine from (W, tick n, trip k) to the visit that starts tick nmax.
    Returns ('nmax',W,n,k), ('halt',W,n,k,...) or ('stuck',W,n,k,...) when the real machine with the clock attached
    does not get back to the form above within rawmax steps. on_visit(n,W) is called at the start of every tick and
    stops the run when it returns True (a phase change lowers n, so nmax alone does not stop at a given visit)."""
    while n<nmax:
        t=(1<<(n-1))-k
        while t>0:
            q=wall(W); pre,S=W[:q],W[q:]; c=cap(S)
            if c>=t: W=pre+adv(S,t); k+=t; t=0; break
            if c: W=pre+adv(S,c); t-=c; k+=c
            st,steps,W2,ex=raw_trip(W)
            if st=='ok' and ex=='B': W=W2; t-=1; k+=1; continue
            r=resync(W,n,k,rawmax)
            log('tick %d trip %d of %d: the trip on %s leaves in %s; machine with the clock: %s after %s steps'%(n,k,1<<(n-1),W if len(W)<12 else (W[:4],'..',W[-6:]),ex or st,r[0],r[1]))
            if r[0]=='halt': return ('halt',W,n,k,r)
            if r[0]!='sync': return ('stuck',W,n,k,r)
            W=dec(r[2]) if '1' in r[2] else []
            n,k=unright(r[3]); t=(1<<(n-1))-k
            log('   new phase: tick %d trip %d, word of %d blocks'%(n,k,len(W)))
        n+=1; k=0
        log('tick %d starts: %d blocks, %d cells'%(n,len(W),sum(W)+len(W)-1))
        if on_visit and on_visit(n,W): return ('stop',W,n,k)
    return ('nmax',W,n,k)

def start():
    """the visit at step 21,020 from the blank tape (start of tick 8 of the second phase), read off the machine"""
    out=subprocess.run([os.path.join(BIN,'visits'),M,'21100','C'],capture_output=True,text=True).stdout.strip().split('\n')
    b=dec(out[-1].split()[2]); assert b[-3:]==[33,1,2]
    return b[:-3],8,0
if __name__=='__main__':
    W,n,k=start()
    r=run(W,n,k,int(sys.argv[1]) if len(sys.argv)>1 else 100,print)
    print(r[0],'at tick',r[2],'trip',r[3])

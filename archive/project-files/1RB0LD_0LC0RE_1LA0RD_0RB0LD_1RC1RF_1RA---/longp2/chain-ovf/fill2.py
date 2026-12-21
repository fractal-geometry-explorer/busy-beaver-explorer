import sys,collections,statistics
here='/home/user/busy-beaver-explorer/holdouts/1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA---/py/transient'
sys.path.insert(0,here)
import casc as C
from sim import load
from parse import wf_tokens, rparse
T=C.T
def step(tape,p,s):
    tr=T[(s,tape.get(p,0))]
    if tr[0]: tape[p]=1
    else: tape.pop(p,None)
    return p+tr[1],tr[2]
def find_start(li):
    tape,p,s,lo,hi=load(li); t=0; p0=p
    while True:
        c=tape.get(p,0)
        if s=='C' and abs(p-p0)<150 and tape.get(p-1,0)==1 and (c,tape.get(p+1,0),tape.get(p+2,0)) in ((0,1,0),(1,1,0),(0,0,0),(1,0,0)):
            r,_=wf_tokens(tape,lo,p-2,0); rr,_i=rparse(tape,p+3,max(tape) if tape else p)
            if r<=4 and rr<=1: return t
        p,s=step(tape,p,s); t+=1
        if p<lo: return None
def pre_of(li):
    t0=find_start(li)
    if t0 is None: return None
    tape,p,s,lo,hi=load(li)
    for _ in range(t0): p,s=step(tape,p,s)
    return lo,''.join(str(tape.get(i,0)) for i in range(lo,p-1))
def chain(pre):
    words=[];i=2
    while i<len(pre):
        for w in ('1000','1010','110'):
            if pre.startswith(w,i): words.append(w); i+=len(w); break
        else: return None
    k=0
    while k<len(words) and words[k]=='1010': k+=1
    return [('t1',None) if w=='110' else ('t0',w=='1010') for w in words[k:]][::-1],k
def cap(rows):
    c=0
    for r in reversed(rows):
        if r[0] in C.DIG: c=2*c+1-int(r[1])
        elif r[0]=='j': c=2*(c-2)+1 if c>=2 else 0
        else: c=c//3
    return c
STEP={('e','j'):('T','e')}
def rr(rows):
    s='10'; w=[]  # greedy re-read over cells
    cells=C.cells(rows)
    i=2
    while i<len(cells):
        if cells.startswith('110',i): w.append('T'); i+=3
        elif cells.startswith('1010',i): w.append('1'); i+=4
        elif cells.startswith('1000',i): w.append('0'); i+=4
        else: break
    return w,cells[i:],cells
res=collections.Counter(); diffs=[]; marg=[]
prev=None
for li in range(int(sys.argv[1]),int(sys.argv[2])):
    cur=pre_of(li)
    if prev is not None and cur is not None:
        (lo0,pre0),(lo1,pre1)=prev,cur
        ch=chain(pre0)
        if ch:
            rs,k=ch; r=C.casc(rs,k)
            if r:
                m,o=r; rows=C.rows_of(o)
                full=C.pabsorb(rows,cap(rows))
                w,rest,cells=rr(full)
                res['re-read: %d cells left at the head'%len(rest)]+=1
                lcp=0
                while lcp<min(len(cells),len(pre1)) and cells[lcp]==pre1[lcp]: lcp+=1
                diffs.append(len(pre1)-lcp)
                res['far end moved by %d'%(lo0-lo1)]+=1
                ch1=chain(pre1)
                if ch1:
                    rs1,k1=ch1; nt=sum(1 for x in rs1 if x[0]=='t1'); marg.append(k1-4*nt-2)
    prev=cur
for x,v in sorted(res.items()): print('%5d  %s'%(v,x))
print('cells of the next overflow chain not predicted by fill + re-read (counted from the engine end): max %d, median %d, mean %.1f'%(max(diffs),statistics.median(diffs),statistics.mean(diffs)))
print('chain length at the next overflow: min %d'%0)
ds=sorted(diffs); print('unpredicted cells: 90%%: %d, 99%%: %d, >100: %d of %d'%(ds[int(.9*len(ds))],ds[int(.99*len(ds))],sum(d>100 for d in ds),len(ds)))
print('next top-run margin k-4t-2: min %d, negative in %d of %d'%(min(marg),sum(m<0 for m in marg),len(marg)))

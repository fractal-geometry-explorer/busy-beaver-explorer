"""weights.py TM Z UP: linear program for visit weights whose running total is bounded below for every right side and excludes all losing plays (needs scipy)."""
# energy LP: weights on the transitions of the upper automaton A
import sys,time,os
ONLY=int(os.environ.get('ONLY','0'))
from collections import deque
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
TM=sys.argv[1];Z=int(sys.argv[2]);AF=sys.argv[3]
T={}
for s,r in enumerate(TM.split('_')):
    for b in (0,1):
        t=r[3*b:3*b+3];T[s,b]=None if t[0]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
L=open(AF).read().split('\n');nA=int(L[0].split()[0]);A={}
for l in L[1:]:
    p=l.split()
    if len(p)==4:A.setdefault((int(p[0]),ord(p[1])-65),[]).append((ord(p[2])-65,int(p[3])))
tid={}
for (q,x),v in sorted(A.items()):
    for y,q2 in v: tid[q,x,y]=len(tid)
nxt={(q,x,y):q2 for (q,x),v in A.items() for y,q2 in v}
asked={}
rows=[]  # (dict coeffs, rhs) meaning sum <= rhs
nv=len(tid);var={}
def V(k):
    global nv
    if k not in var: var[k]=nv;nv+=1
    return var[k]
# product
st=[('i',c,0,0) for c in (0,1)];seen=set(st);dq=deque(st);zero=[V(('p',)+s) for s in st];idles=[]
def runc(c,qo,x,qi,s):
    r=T[s,c]
    if r is None: return None
    w,d,n=r
    return ('L',w,n) if d<0 else ('R',w,n)
def add(k):
    if k not in seen: seen.add(k);dq.append(k)
    return V(('p',)+k)
ih=0
while dq:
    k=dq.popleft();me=V(('p',)+k)
    outs=[]
    if k[0]=='i':
        _,c,qo,qi=k;idles.append(me)
        for x in (0,1,4,5): outs.append((c,qo,x,qi,x,{}))
    else:
        _,c,qo,x,qi,n=k
        for y,q2 in A.get((qi,n),[]): outs.append((c,qo,x,q2,y,{tid[qi,n,y]:-1}))
    for c,qo,x,qi,s,w in outs:
        r=runc(c,qo,x,qi,s)
        if r is None: ih+=1;continue
        w=dict(w)
        if r[0]=='L':
            t=(qo,x,r[2])
            if t not in nxt: continue   # not a word of the upper automaton: cannot happen
            w[tid[t]]=w.get(tid[t],0)+1;k2=('i',r[1],nxt[t],qi)
        else: k2=('w',r[1],qo,x,qi,r[2])
        v2=add(k2)
        # phi(s') <= phi(s)+w
        co={v2:1};co[me]=co.get(me,0)-1
        for a,b in w.items(): co[a]=co.get(a,0)-b
        rows.append((co,0))
np_=len(seen)
# edge game
P0=('1'+'10111011010111011101100'*9)[:Z]
P0='1101110110101110111011001011101101011101'
while len(P0)<Z:P0+=P0[len(P0)-23]
P0=P0[:Z];begs={P0};bq=deque([P0]);gs={};gq=deque();c0=V('c');loss=0
def run(t,s,left):
    t=list(t);p=-1 if left else len(t)-1;first=left;blank=False
    while True:
        if p<0:
            if s==4 and not first: return ('E',''.join(t[:Z]))
            first=False;t.insert(0,'0');p=0;blank=True
        if p==len(t): return ('Q',''.join(t),s)
        r=T[s,int(t[p])]
        if r is None: return ('H',) if blank else ('I',)
        blank=False;t[p]=str(r[0]);p+=r[1];s=r[2]
cache={}
def crun(t,s,left):
    k=(t,s,left)
    if k not in cache: cache[k]=run(*k)
    return cache[k]
ups=[];grow=[];lossn=set()
def gadd(t,s,q,par,w):
    k=(t,s,q);new=k not in gs
    if new: gs[k]=V(('g',)+k);gq.append(k)
    if par is None: ups.append(gs[k])
    else: grow.append((par,w,gs[k]))
while bq or gq:
    if bq:
        r=crun(bq.popleft(),4,True)
        if r[0]=='E':
            if r[1] not in begs: begs.add(r[1]);bq.append(r[1])
            continue
        if r[0]=='H': print('unavoidable loss');continue
        if r[0]=='I': continue
        gadd(r[1],r[2],0,None,None);continue
    t,s,q=k=gq.popleft();me=gs[k]
    for y,q2 in A.get((q,s),[]):
        r=crun(t,y,False);w=tid[q,s,y]
        if r[0]=='H':
            loss+=1
            if ONLY and loss!=ONLY: continue
            lossn.add(me);rows.append(({me:1,w:1,c0:1},-1))
        elif r[0]=='E':
            if r[1] not in begs: begs.add(r[1]);bq.append(r[1])
        elif r[0]=='Q': gadd(r[1],r[2],q2,me,w)
pre={}
for a,w,b_ in grow: pre.setdefault(b_,[]).append(a)
co=set(lossn);stk=list(co)
while stk:
    v=stk.pop()
    for a in pre.get(v,[]):
        if a not in co: co.add(a);stk.append(a)
print('edge nodes that can lead to a loss',len(co))
for a,w,b_ in grow:
    if a in co and b_ in co: rows.append(({a:1,w:1,b_:-1} if a!=b_ else {w:1},0))
print('weights',len(tid),'product',np_,'edge',len(gs),'begs',len(begs),'loss',loss,'inner halts',ih,'rows',len(rows),'vars',nv,flush=True)
lb=[-1000]*nv;ub=[1000]*nv
lb=np.array(lb,float);ub=np.array(ub,float)
for z in zero: ub[z]=0
for i in idles: lb[i]=0
for u in ups: lb[u]=0
lb[c0]=0
I=[];Jx=[];X=[];b=[]
for i,(co,r) in enumerate(rows):
    b.append(r)
    for j,x in co.items(): I.append(i);Jx.append(j);X.append(x)
M=coo_matrix((X,(I,Jx)),shape=(len(rows),nv)).tocsr()
t=time.time();res=linprog(np.zeros(nv),A_ub=M,b_ub=b,bounds=np.c_[lb,ub],method='highs')
print(res.status,res.message[:80],round(time.time()-t))
if res.status==0:
    for k,i in sorted(tid.items()):
        if abs(res.x[i])>1e-6: print(k[0],chr(65+k[1])+chr(97+k[2]),round(res.x[i],3),'->',nxt[k])
    print('c',res.x[c0])

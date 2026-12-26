"""Is there a price for every group of K+1 neighbouring cells, and a number for every local situation, that pay for each cell the block at the
right end loses?  Linear program over all local situations with K cells on each side of the head (no 00 away from the head, left end left out).
e is the least share of a lost cell that stays unpaid: 0 would bound the loss, 1 means that prices do not help at all.
    python3 py/window_prices.py K        (needs scipy; K = 8 takes a few seconds)"""
import sys,time,collections
import numpy as np, scipy.sparse as sp
from scipy.optimize import linprog
K=int(sys.argv[1]); LEFTEND=int(sys.argv[2]) if len(sys.argv)>2 else 0
T={'A':[(1,1,'B'),(0,1,'D')],'B':[(0,-1,'C'),(1,-1,'D')],'C':[(1,1,'A'),(1,-1,'A')],'D':[(1,1,'E'),(1,-1,'B')],'E':[None,(0,1,'F')],'F':[(1,1,'A'),(1,1,'F')]}
# situation: (L string of K chars, state, R string: K+1 chars incl head, or shorter/equal ending in '#', parity, tail)
def wall(L,q,Rcells,p,tail):
    # head is just stepping on first block cell. Rcells empty. simulate
    N=60+p; base=len(L); t=[int(c) if c!='.' else 0 for c in L]+[1]*N+[int(c) for c in tail]+[0]*40
    h=base; mid=base+30; n=0
    while 1:
        s=mid
        if h<mid:
            while t[s-1]==1 and s-1>h: s-=1
            if t[h]==1 and s==h+1: s=h
            if h<s: break
        a=T[q][t[h]]
        if a is None: return None
        t[h]=a[0]; h+=a[1]; q=a[2]; n+=1
        if n>5000: raise Exception('long')
    # block = s..e
    e=mid
    while t[e]==1:e+=1
    tl=t[e:]
    while tl and tl[-1]==0: tl.pop()
    return t,h,q,s,e-s-N,''.join(map(str,tl)),(e-s)&1
def norm(cells,q,h,marker):
    pass
def exts_left(s):  # chars that may stand left of s[0]
    if s[0]=='.': return ['.']
    r=['1'] if s[0]=='0' else ['0','1']
    if LEFTEND: r=r+['.']
    return r
def succ(S):
    L,q,R,m=S   # m None or (p,tail)
    c=R[0]; a=T[q][1 if c=='1' else 0]
    if a is None: return 'HALT'
    before=L+R
    nc=str(a[0]); q2=a[2]; out=[]
    if a[1]==1:
        L2=L+nc; R2=R[1:]
        if R2=='' : # step on the block
            r=wall(L2,q2,'',m[0],m[1])
            if r is None: return 'HALT'
            t,h,q3,s,dN,tl,p=r
            # cells 0..s-1 are left part; keep '.' chars of L2
            cells=''.join('.' if i<len(L2) and L2[i]=='.' and t[i]==0 else str(t[i]) for i in range(s))
            out.append(((cells[max(0,h-K):h],q3,cells[h:],(p,tl)),before,cells,dN)); return out
        after=L2+R2
        L3=L2[1:]
        if m is not None: out.append(((L3,q2,R2,m),before,after,0))
        else:
            for ch in (['1'] if R2[-1]=='0' else ['0','1']): out.append(((L3,q2,R2+ch,None),before,after,0))
            if R2[-1]=='0' or 1:
                if R2[-1]=='0':
                    for mm in MARK: out.append(((L3,q2,R2,mm),before,after,0))
        return out
    else:
        after=L+nc+R[1:]
        R2=L[-1]+nc+R[1:]; L2=L[:-1]; mm=m
        if len(R2)>K+1: R2=R2[:K+1]; mm=None
        for ch in exts_left(L2): out.append(((ch+L2,q2,R2,mm),before,after,0))
        return out
MARK=set()
def run_start():
    # real run to get a start
    t=collections.defaultdict(int);h=0;q='A';n=0;lo=hi=0
    while n<3000000 or not (q=='B' and t[h]==0 and t[h+1]==1 and all(t[h+1+i] for i in range(50))):
        a=T[q][t[h]];t[h]=a[0];h+=a[1];q=a[2];n+=1
        lo=min(lo,h);hi=max(hi,h)
    L=''.join(str(t[i]) for i in range(h-K,h)); e=h+1
    while t[e]:e+=1
    tl=''.join(str(t[i]) for i in range(e,hi+1)).rstrip('0')
    return (L,q,'0',((e-h-1)&1,tl))
st=run_start(); print('start',st)
MARK.add(st[3]); 
while 1:
    idx={st:0}; order=[st]; edges=[]; halts=0; nm=len(MARK); i=0
    while i<len(order):
        S=order[i]; r=succ(S)
        if r=='HALT': halts+=1; 
        else:
            for S2,b,a,d in r:
                if S2[3] is not None: MARK.add(S2[3])
                if S2 not in idx: idx[S2]=len(order); order.append(S2)
                edges.append((i,idx[S2],b,a,d))
        i+=1
    if len(MARK)==nm: break
print('K',K,'situations',len(order),'edges',len(edges),'halts',halts,'marks',len(MARK),sorted(MARK)[:12],'dN',collections.Counter(e[4] for e in edges),flush=True)
win={}
def W(s): return [s[i:i+K+1] for i in range(len(s)-K)]
rows=[];cols=[];vals=[];b=[];seen=set();r=0
ns=len(order)
for i,j,be,af,d in edges:
    c=collections.Counter(W(af)); c.subtract(W(be))
    key=(i,j,d,tuple(sorted((k,v) for k,v in c.items() if v)))
    if key in seen: continue
    seen.add(key)
    # dP = sum c*w + g_j-g_i <= dN + e*lost
    if i!=j: rows+= [r,r]; cols+=[j,i]; vals+=[1,-1]
    for k,v in c.items():
        if v and set(k)!={'.'}: rows.append(r);cols.append(ns+win.setdefault(k,len(win)));vals.append(v)
    if d<0: rows.append(r);cols.append(-1);vals.append(d)
    b.append(d); r+=1
nv=ns+len(win)+1
cols=[c if c>=0 else nv-1 for c in cols]
A=sp.csr_matrix((vals,(rows,cols)),shape=(r,nv)); cvec=np.zeros(nv);cvec[-1]=1
t0=time.time()
res=linprog(cvec,A_ub=A,b_ub=b,bounds=[(None,None)]*ns+[(0,None)]*len(win)+[(0,1)],method='highs-ipm' if ns>3000 else 'highs')
print('status',res.status,res.message[:60],'e=',res.fun,'time',round(time.time()-t0),flush=True)
if res.fun is not None:
    w=sorted(((res.x[ns+j],k) for k,j in win.items()),reverse=True)[:12]; print(w)

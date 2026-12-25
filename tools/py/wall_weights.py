#!/usr/bin/env python3
"""A regular stretch of period P at one end of the tape as a wall with modes and a length D, and what weights can say about D.

The machine is seen as a head on the rest of the tape, a wall that answers according to its mode, and the counter D.  The answers
are taken from direct simulation with two different lengths and must agree.  The program closes the set of local situations
(K cells on each side of the head, D not looked at) and says if a halt is in it.  If not, it looks by linear programming for
non-negative weights of all groups of K + 1 neighbouring cells such that  D - weights  falls by at most e at each entry of the
head into the wall, and prints the least e.  e <= 0 would mean that the stretch never runs out (see also
holdouts/1RB1LA_1RC1RD_0LA0LD_1RE1LC_0RF0LF_---0RA/py/weights.py).  Needs scipy.

usage: wall_weights.py MACHINE END P K START     END: R or L, the end with the stretch; START: first step looked at, e.g. 1e5
"""
import sys,collections,time
import numpy as np,scipy.sparse as sp
from scipy.optimize import linprog
M,side,P,k,n0=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),int(float(sys.argv[5]))
TR={}
for s,w in enumerate(M.split('_')):
  for b in(0,1):
    t=w[3*b:3*b+3];TR[s,b]=None if t[0]=='-' else (int(t[0]),1 if (t[1]=='R')==(side=='R') else -1,ord(t[2])-65)
class Odd(Exception):pass
def norm(r):
  n=len(r);best=(0,0);i=0
  while i<n-P:
    if r[i]==r[i+P]:
      j=i
      while j<n-P and r[j]==r[j+P]: j+=1
      if j-i>best[0]: best=(j-i,i)
      i=j
    else: i+=1
  ln,st=best
  if ln<4*P or ln<20: raise Odd('no wall in '+r)
  en=st+ln+P
  return r[:st],(r[st:st+P],(en-st)%P,r[en:].rstrip('0')),en-st
MOD=[];TOKID={};BASE=0x100
def tok(m):
  if m not in TOKID: TOKID[m]=chr(BASE+len(MOD));MOD.append(m)
  return TOKID[m]
def istok(c): return ord(c)>=BASE and c!='_'
def expand(m,N): w,res,tail=m;L=N*P+res;return (w*(N+2))[:L]+tail
def simul(t0,p0,s0,cut,n,limit=200000):
  # n = length of tape; two passes: find the last time the head is furthest right, then scan
  t=dict(t0);p=p0;s=s0;mx=p;st=0
  lim=cut
  while True:
    a=TR[s,t.get(p,0)]
    if a is None: return None
    t[p]=a[0];p+=a[1];s=a[2];st+=1
    if p>=mx and p>=n-4*P-12: # deep: at the right end
      mx=p
      e=p-1
      # regular stretch left of the head, junk of at most 2P+12 cells
      bj=None
      for a0 in range(0,2*P+13):
        x=e-a0
        if x-P>=0 and all(t.get(x-i,0)==t.get(x-i-P,0) for i in range(min(3*P+8,max(0,x-P+1)))) and x-P-3*P-8>=0: bj=x;break
      if bj is not None:
        x=bj
        while x-P>=0 and t.get(x,0)==t.get(x-P,0): x-=1
        lim=max(x-P+1,1)
      else: raise Odd('no stretch at the end')
    if p<lim:
      top=max(t);R=''.join(str(t.get(i,0)) for i in range(lim,top+1))
      u,m,D=norm(R)
      return ''.join(str(t.get(i,0)) for i in range(lim)),u,m,D,s
    if st>limit: raise Odd('long')
cache={}
def enter(tk,q,lw):
  key=(tk,q,lw)
  if key in cache: return cache[key]
  out=[]
  for N in (14 if P>2 else 30,17 if P>2 else 35):
    r=expand(MOD[ord(tk)-BASE],N);t=dict(enumerate(map(int,lw+r)))
    e=simul(t,len(lw),q,len(lw),len(lw)+len(r))
    m=MOD[ord(tk)-BASE]
    out.append(None if e is None else (e[0],e[1],e[2],e[3]-(N*P+m[1]),e[4]))
  if out[0]!=out[1]: raise Odd('not uniform %r'%(out,))
  e=out[0]
  if e is not None: e=(e[0],e[1],tok(e[2]),e[3],e[4])
  cache[key]=e;return e
def start():
  t={};p=s=lo=hi=0;n=0;tried=0
  while True:
    a=TR[s,t.get(p,0)];t[p]=a[0];p+=a[1];s=a[2];n+=1
    lo=min(lo,p)
    if p>hi:
      hi=p
      if n>=n0:
        t2={i-lo:t.get(i,0) for i in range(lo,hi+1)};tried+=1
        try:
          L=hi-lo+1
          e=simul(t2,p-lo,s,1,L-1)
          if e: return e[0],e[1],tok(e[2]),e[3],e[4],n
        except Odd as x:
          if tried>50: raise
pad='_'
def closure(cap=60000):
  w,u,m,D,s,n=start()
  print('start: step',n,'left',len(w),'front',u,'mode',MOD[ord(m)-BASE],'D',D,flush=True)
  GL=collections.defaultdict(set);GR=collections.defaultdict(set);wL=collections.defaultdict(set);wR=collections.defaultdict(set);redo=set()
  def addL(g):
    if g[0] not in GL[g[1:]]: GL[g[1:]].add(g[0]);redo.update(wL[g[1:]])
  def addR(g):
    if g[-1] not in GR[g[:-1]]: GR[g[:-1]].add(g[-1]);redo.update(wR[g[:-1]])
  def rgrams(u,m): r=u+m+pad*(k+1);return [r[i:i+k+1] for i in range(len(u))]
  addL('0'*(k+1));fl='0'*(k+2)+w
  for i in range(k,len(fl)-1): addL(fl[i-k:i+1])
  for g in rgrams(u,m): addR(g)
  st=(s,fl[-1-k:-1],fl[-1],(u+m+pad*k)[:k]);seen={st:0};todo=[st];edges={};halts=[]
  def succ(c):
    st,l,x,r=c;a=TR[st,int(x)]
    if a is None: halts.append(c);return
    w=str(a[0])
    if a[1]<0:
      g=w+r;addR(g);wL[l].add(c)
      for f in list(GL[l]): yield (a[2],f+l[:-1],l[-1],g[:-1]),0,(('r',g),),(('l',f+l),),0
    elif not istok(r[0]):
      g=l+w;addL(g);wR[r].add(c)
      for f in list(GR[r]): yield (a[2],g[1:],r[0],r[1:]+f),0,(('l',g),),(('r',r+f),),0
    else:
      g=l+w;addL(g);e=enter(r[0],a[2],g)
      if e is None: halts.append(c);return
      kept,u,m,dD,q=e;plus=[('l',g)]
      for i in range(len(g),len(kept)): addL(kept[i-k:i+1]);plus.append(('l',kept[i-k:i+1]))
      for z in rgrams(u,m): addR(z);plus.append(('r',z))
      ws=[kept if len(kept)>len(g) else g];bey=len(ws[0])-len(kept)
      while len(ws[0])-bey<k+1:
        nw=[]
        for v in ws: wL[v[:k]].add(c);nw+=[f+v for f in GL[v[:k]]]
        ws=nw
        if not ws: return
      for v in ws:
        z=len(v)-bey
        yield (q,v[z-1-k:z-1],v[z-1],(u+m+pad*k)[:k]),dD,tuple(plus),tuple(('l',v[i-k:i+1]) for i in range(z-1,len(v))),1
  while todo and not halts and len(seen)<cap:
    c=todo.pop()
    for e in succ(c):
      edges[(c,)+e]=1
      if e[0] not in seen: seen[e[0]]=len(seen);todo.append(e[0])
    todo.extend(redo);redo.clear()
  return seen,edges,halts,D,bool(todo)
def lp(edges,weights):
  var={'e':0};I=[];J=[];V=[];B=[]
  for n,(c,c2,dD,plus,minus,en) in enumerate(edges):
    a={}
    if c!=c2: a[c2]=1;a[c]=-1
    if weights:
      for g in plus: a[g]=a.get(g,0)+1
      for g in minus: a[g]=a.get(g,0)-1
      a.pop(('l','0'*(k+1)),None)
    if en: a['e']=-1
    for x,v in a.items():
      if v: I.append(n);J.append(var.setdefault(x,len(var)));V.append(v)
    B.append(dD)
  c=np.zeros(len(var));c[0]=1
  bd=[(None,None) if (x=='e' or len(x)==4) else (0,None) for x in var]
  bd[0]=(-50,None)
  r=linprog(c,sp.csr_matrix((V,(I,J)),shape=(len(B),len(var))),B,bounds=bd,method='highs-ipm',options={'time_limit':60})
  return round(r.fun,4) if r.status==0 else r.message[:60]
try:
  t0=time.time();seen,edges,h,D,more=closure()
  print(M,side,'P',P,'k',k,'configs',len(seen),'edges',len(edges),'modes',len(MOD),'HALT %r'%(h[0],) if h else 'cap' if more else 'closed','%.0fs'%(time.time()-t0),flush=True)
  if not h and not more: print('   least e: no weights',lp(edges,False),' weights',lp(edges,True))
except Odd as x: print(M,side,P,k,'ODD',str(x)[:300])

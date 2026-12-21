import sys,collections,time,pickle; sys.path.insert(0,'py')
import absm
from counter import *
from tparse import parse_tokens
from fastabs import fstep_fb as fstep
M=sys.argv[1]; K=int(sys.argv[2]); secs=float(sys.argv[3]); TB=int(sys.argv[4]); ntop=int(sys.argv[5])
H=2**int(sys.argv[6]); TH=2**TB
fatal=[]; orig=absm.ins
def ins2(P):
    if len(P)>1 and isinstance(P[-1],tuple) and len(P[-1])==3 and P[-1][0]==1 and P[-1][1]==1 and P[-1][2]<=1: fatal.append(list(P[-4:]))
    return orig(P)
absm.ins=ins2
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(1,H,H)]
    return it
st,s0,k0=first_K(M); cnt=[0]; got=[None]
def lg(steps,sweeps,state,why,pre):
    cnt[0]+=1
    if cnt[0]>=K: got[0]=parse_tokens(build(*state)); return False
    return True
drive(st,s0,k0,lg)
it,a,b=got[0]; it=trim(it)
def f(x):
  if x in('M','I'): return x
  g=lambda n: str(n) if n<10**7 else '~2^%d'%n.bit_length()
  if x[0]=='Y': return 'Y'+g(x[1])
  return 'd%d(%s,%s)'%(x[0],g(x[1]),g(x[2]))
hist=collections.deque(maxlen=8)
t0=time.time(); n=0; prev=None; rules=collections.Counter(); maxlen=0; lastsave=t0
while time.time()-t0<secs:
    hist.append((list(it),a,b))
    try: it,a,b,r,k=fstep(it,a,b)
    except Exception as e: print('NI',n,e,' '.join(f(x) for x in it[:16])); break
    it=trim(it)
    if a<H: a=H+(a%2)
    if b<H: b=H+(b%2)
    n+=1; rules[r]+=1; maxlen=max(maxlen,len(it))
    if fatal: print('FATAL',n,[f(x) for x in fatal[-1]],' '.join(f(x) for x in it[:16])); break
    s=' '.join(f(x) for x in it[:ntop])
    if s!=prev: print(n,r,len(it),s); prev=s; sys.stdout.flush()
print('steps',n,'maxlen',maxlen,rules)
pickle.dump((it,a,b,n,list(hist)),open('symrun_%s_%s_%s.pkl'%(M,TB,sys.argv[6]),'wb'))

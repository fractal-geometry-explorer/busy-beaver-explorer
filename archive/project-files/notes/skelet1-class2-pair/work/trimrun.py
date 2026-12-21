import sys,collections,time,pickle; sys.path.insert(0,'py')
import absm
from counter import *
from tparse import parse_tokens
from fastabs import fstep
from absrle import fmtI
M=sys.argv[1]; TB=int(sys.argv[2]); secs=float(sys.argv[3]); ntop=int(sys.argv[4])
TH=2**TB; H=2**(TB+60)
fatal=[]
orig=absm.ins
def ins2(P):
    if len(P)>1 and isinstance(P[-1],tuple) and len(P[-1])==3 and P[-1][0]==1 and P[-1][1]==1 and P[-1][2]<=1: fatal.append(list(P[-4:]))
    return orig(P)
absm.ins=ins2
HB=2**(TB+300)
from trim2 import capmid
def trim(it):
    return capmid(it)
    for i,x in enumerate(it):
        if i<ntop: continue
        if isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(0,HB,HB)]
    return it
st,s0,k0=first_K(M); got=[None]
def lg(steps,sweeps,state,why,pre): got[0]=parse_tokens(build(*state)); return False
drive(st,s0,k0,lg)
it,a,b=got[0]; it=trim(it)
def f(x):
  if x in('M','I'): return x
  g=lambda n: str(n) if n<10**7 else '~2^%d'%n.bit_length()
  if x[0]=='Y': return 'Y'+g(x[1])
  return 'd%d(%s,%s)'%(x[0],g(x[1]),g(x[2]))
t0=time.time(); n=0; prev=None; rules=collections.Counter(); maxlen=0
while time.time()-t0<secs:
    try: it,a,b,r,k=fstep(it,a,b)
    except Exception as e: print('NI',n,e,' '.join(f(x) for x in it[:14])); break
    it2=trim(it)
    if it2 is not it: a+=HB; b+=2*HB
    it=it2; n+=1; rules[r]+=1; maxlen=max(maxlen,len(it))
    if fatal: print('FATAL',n,fatal[-1]); break
    s=' '.join(f(x) for x in it[:ntop])
    if s!=prev: print(n,r,len(it),s); prev=s; sys.stdout.flush()
print('steps',n,'maxlen',maxlen,rules)
pickle.dump((it,a,b),open('trimrun_%s.pkl'%M,'wb'))

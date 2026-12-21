import sys,collections
import absm
from absm import step, normalize
from absrle import fmtI
H=2**200
fatal=[]
orig=absm.ins
def ins2(P):
    if len(P)>1 and isinstance(P[-1],tuple) and len(P[-1])==3 and P[-1][0]==1 and P[-1][1]==1 and P[-1][2]<=1: fatal.append(list(P[-4:]))
    return orig(P)
absm.ins=ins2
def big(n): return n>=2**100
def isbound(x):
    if x=='M' or (isinstance(x,tuple) and x[0]=='Y'): return True
    k,u,v=x
    return (k==0 and u==0) or (k==1 and u==1) or v<=1
def trim(it):
    # keep everything up to the first boundary item that has big numbers (the fresh region's top), then one fresh digit
    for i,x in enumerate(it):
        if isinstance(x,tuple) and len(x)==3 and (big(x[1]) or big(x[2])) and isbound(x):
            return it[:i+1]+[(1,H,H)]
        if isinstance(x,tuple) and x[0]=='Y' and big(x[1]): return it[:i+1]+[(1,H,H)]
        if isinstance(x,tuple) and len(x)==3 and big(x[1]) and big(x[2]): return it[:i]+[(1,H,H)]
    return it
top=eval(sys.argv[1]); N=int(sys.argv[2])
it=top+[(1,1,H),(1,H,H)]; a=b=H+1
def f(x):
  if x in('M','I'): return x
  if x[0]=='Y': return 'Y%s'%(x[1] if x[1]<10**6 else 'H')
  g=lambda n: str(n) if n<10**6 else 'H'
  return 'd%d(%s,%s)'%(x[0],g(x[1]),g(x[2]))
prev=None; rules=collections.Counter()
for n in range(N):
    try: it,a,b,r=step(it,a,b)
    except Exception as e: print('NI',n,e,' '.join(f(x) for x in it)); break
    rules[r]+=1
    it=trim(it); a=b=H+1 if a<H else a
    s=' '.join(f(x) for x in it)
    if fatal: print('FATAL ins on W(1,1)',n,fatal[-1],s); break
    if s!=prev and (n<200 or n%1000==0): print(n,r,s)
    prev=s
print(n,rules)

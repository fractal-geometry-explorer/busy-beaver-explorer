import sys,time,collections,random
from absrle import fmtI
from absm import normalize
from fastabs import fstep
random.seed(int(sys.argv[3]))
top=eval(sys.argv[1]); secs=float(sys.argv[2]); F=int(sys.argv[4]); n1=int(sys.argv[5])
C1=[(random.randint(0,1),random.randint(2,9),random.randint(2**F,2**(F+1))) for _ in range(n1)]
C2=[(random.randint(0,1),random.randint(2,9),random.randint(2**F,2**(F+1))) for _ in range(2)]
it=top+[(1,1,2**F)]+C1+C2; a,b=2**(F+2),2**(F+2)+1
it,a,b=normalize(it,a,b); prev=None; t0=time.time(); n=0; rules=collections.Counter()
def f(x):
  if x in('M','I'): return x
  if x[0]=='Y': return 'Y%s'%(x[1] if x[1]<10**4 else '~2^%d'%x[1].bit_length())
  g=lambda n: str(n) if n<10**4 else '~2^%d'%n.bit_length()
  return 'd%d(%s,%s)'%(x[0],g(x[1]),g(x[2]))
while time.time()-t0<secs:
    try: it,a,b,r,k=fstep(it,a,b)
    except Exception as e: print('NI',n,e,' '.join(f(x) for x in it[:12])); break
    n+=1; rules[r]+=1
    s=' '.join(f(x) for x in it[:7])
    if s!=prev: print(n,r,len(it),s,'a~2^%d'%a.bit_length()); prev=s; sys.stdout.flush()
print(n,rules,len(it))

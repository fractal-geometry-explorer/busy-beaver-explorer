import pickle,sys
from absrle import oracle,fmtI,toks
from tparse import parse_tokens
from absm import step
it,a,b,n,hist=pickle.load(open(sys.argv[1],'rb'))
def f(x):
  if x in('M','I'): return x
  g=lambda n: str(n) if n<10**7 else '~2^%d'%n.bit_length()
  if x[0]=='Y': return 'Y'+g(x[1])
  return 'd%d(%s,%s)'%(x[0],g(x[1]),g(x[2]))
for (x,aa,bb) in hist[-4:]: print(' '.join(f(y) for y in x[12:]),'| a~2^%d'%aa.bit_length())
# exact oracle from the state 3 back: use small a,b? keep real
x,aa,bb=hist[-1]
st=(x,aa,bb)
for j in range(6):
    r=oracle(*st)
    if r=='HALT': print('ORACLE HALT after',j,'sweeps'); break
    p=parse_tokens(r)
    if p is None: print('noparse'); break
    print('oracle',j,' '.join(f(y) for y in p[0][12:]))
    st=p

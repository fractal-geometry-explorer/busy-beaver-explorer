import pickle,sys
from fastabs import fstep
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
def f(x):
  if x=='M' or x=='I': return x
  if x[0]=='Y': return 'Y%d'%x[1]
  k,u,v=x; g=lambda n: str(n) if n<1000 else '~2^%d'%n.bit_length()
  return ('W' if k==1 and u==1 else 'd%d'%k)+'(%s,%s)'%(g(u),g(v))
for s in range(int(sys.argv[1])):
    it,a,b,r,k=fstep(it,a,b)
    print(s,r,'K~2^%d'%k.bit_length(),len(it),' '.join(f(x) for x in it[12:24]),'...',' '.join(f(x) for x in it[-3:]))

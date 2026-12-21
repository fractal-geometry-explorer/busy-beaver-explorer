import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
def L(x): return x.bit_length()
for n in range(12):
    t,s=split(it)
    print(n,'run len',len(s),'a 2^%d'%L(a),'| run top 12 (k,log u,log v):',' '.join('%d:%d,%d'%(x[0],L(x[1]),L(x[2])) for x in s[:12]))
    print('    run bottom 8 (exact):',s[-8:])
    it,a,b,r,k=fstep(it,a,b); print('   ->',r,'K 2^%d'%L(k))

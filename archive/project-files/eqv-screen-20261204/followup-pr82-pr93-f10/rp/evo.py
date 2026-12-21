import sys,pickle
sys.path.insert(0,'/home/user/eqv/rp')
from rpw import *
s=SimW(sys.argv[2])
L,R,q,d,r=pickle.load(open(sys.argv[1],'rb'))
s.L=Stk(L,0); s.R=Stk(R,1); s.q=q; s.d=d
def f(b): return ''.join(map(str,b.t)) if len(b.t)<30 else 'W%d'%len(b.t)
def show():
    return ' '.join('%s^%s'%(f(b),c if len(str(c))<9 else '1e%d'%(len(str(c))-1)) for b,c in s.L[::-1][:9])
for i in range(int(sys.argv[3])):
    s.canon(s.L,0); s.canon(s.R,1)
    s.run(s.nmacro+int(sys.argv[4]))
    print(s.nmacro, chr(65+s.q), s.d, '| L:',show(),'| Rlen',len(s.R),flush=True)

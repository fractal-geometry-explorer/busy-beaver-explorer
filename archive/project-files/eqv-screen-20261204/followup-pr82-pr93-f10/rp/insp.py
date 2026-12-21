import sys,pickle
sys.path.insert(0,'/home/user/eqv/rp')
import rpw
from rpw import *
L,R,q,d,r=pickle.load(open(sys.argv[1],'rb'))
def f(e):
    b,c=e
    if not hasattr(b,'t'): return str(b)
    bs=''.join(map(str,b.t)) if len(b.t)<24 else 'W%d(%s..%s)'%(len(b.t),''.join(map(str,b.t[:6])),''.join(map(str,b.t[-6:])))
    cs=str(c); cs=cs if len(cs)<10 else '1e%d'%(len(cs)-1)
    return bs+'^'+cs
print(chr(65+q),d)
print('L top:',' '.join(f(e) for e in L[::-1][:25]))
print('R top:',' '.join(f(e) for e in R[::-1][:25]))

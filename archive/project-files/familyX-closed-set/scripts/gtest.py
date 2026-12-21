import sys, time
sys.path.insert(0,'.')
from rlang import RLang
from fix2 import run_top
from zparse import zparse
G=sys.argv[1]
L=RLang(G); t=time.time()
import vxrec as vx
R0=int(sys.argv[2]) if len(sys.argv)>2 else 4
x=vx.VX(vx.M1); x.start()
while x.round_no<R0: x.round()
w=x.word(); m=0
while w.startswith('00110',5*m): m+=1
top=w[5*m:]
print('top member',L.member(top))
res=run_top(L,top)
print(res[0],'%.1fs'%(time.time()-t), res[1:] if res[0]=='CLOSED' else '', 'badtop:',getattr(L,'badtop',None) and str(L.badtop)[:200])
def W_(q): return L.wit.get(q, L.rep.get(q,'?')) or '?'
def tok(w): return ''.join(zparse(w)[1]) if w and w!='?' else w
def show(q,d=0,maxd=10):
    if d>maxd: return
    y=L.why.get(q)
    print('  '*d+(str(y[0]) if y else 'None'),'|',W_(q)[:80])
    if y:
        for z in y[1:]:
            if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): show(z,d+1,maxd)
if res[0]=='BAD': print('window',res[1],'arg witness',res[3][:80]); show(res[2])
if res[0]=='EMPTY': print('witness',res[2][:100]); 
if res[0]=='EMPTY':
    y=res[1]; print(y[0] if y else None)
    for z in (y or [])[1:]:
        if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): show(z)
bt=getattr(L,'badtop',None)
if bt:
    print('BADTOP', bt[0])
    for z in bt[1:]:
        if isinstance(z,tuple) and len(z)==2 and isinstance(z[0],frozenset): print('  state', W_(z), L.boundary(z)); show(z,0,4)

import sys, time, json
from lazy3 import Lazy3, INF
def spec(x):
    if x=='-': return None
    F,B,l=x.split(','); return (F,B,int(l))
tm,ls,rs,secs=sys.argv[1],spec(sys.argv[2]),spec(sys.argv[3]),float(sys.argv[4])
z=Lazy3(tm,ls,rs); t0=time.time(); k=0
while time.time()-t0<secs:
    r=z.run(200000)
    k+=1
    if r: print('HALT', z.summary()); break
    if k%5==0:
        S=z.summary()
        tl=lambda T: ' '.join(''.join(map(str,c))+('+%d'%p.bit_length() if p else '') for c,p in list(T.tail)[:12])
        print('%.0fs'%(time.time()-t0), S, '| Ltail', tl(z.Ls), '| Rtail', tl(z.Rs), flush=True)

exec(open('/tmp/gc/ext2.py').read().split("if __name__")[0])
exec(open('/tmp/gc/rpn.py').read())
import itertools
BOR0={'m':'PM','0':'m','1':'P0','2':'1','3':'P2'}; UP={'m':'0','1':'2','3':'F4'}
def borx(ws,d0):
    rout=rpn([],list(ws)); p=rout[0]; rest=rout[1:]
    if d0=='0': return list(reversed(rest))+[BOR0[p]],'2'
    if d0 in '12':
        r2=rpn([],list(reversed(rout))); q=r2[0]
        return list(reversed(r2[1:]))+[q],{'1':'m','2':'0'}[d0]
    if p in '02': return list(reversed(rest))+[{'0':'P0','2':'P2'}[p]],'1'
    x=UP[p]; r2=rpn([],list(reversed([x]+rest))); q=r2[0]
    return list(reversed(r2[1:]))+[BOR0[q]],'1'
from collections import Counter
C=Counter(); F={}
for n in range(1,8):
  for ws in itertools.product('m0123',repeat=n):
    for d0 in '0123':
      if not invx(ws,d0): continue
      try: w2,d2=borx(ws,d0)
      except Stuck as e: C[('stuck',d0)]+=1; F.setdefault(('stuck',d0),(ws,d0,e)); continue
      ok=okd(w2+[d2,'0']); val_ok = valx(w2+[d2])==valx(list(ws)+[d0])-2
      std=all(x in 'm0123' for x in rpn([],list(ws)))
      C[(d0,ok,val_ok)]+=1
      if not ok: F.setdefault((d0,n),(ws,d0,w2,d2))
print(C)
for k,v in sorted(F.items()): print(k,v)
print('---all failures n<=5')
for n in range(1,6):
  for ws in itertools.product('m0123',repeat=n):
    for d0 in '0123':
      if not invx(ws,d0): continue
      w2,d2=borx(ws,d0)
      if not okd(w2+[d2,'0']): print(' '.join(ws),'|',d0,'->',' '.join(w2),'|',d2, ' pass:',' '.join(reversed(rpn([],list(ws)))))

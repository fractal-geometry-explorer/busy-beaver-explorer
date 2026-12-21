exec(open('/tmp/gc/dfa2.py').read().split('# language inclusion')[0])
import itertools
def okd(w): return run('S',w) is not None
LOWC={'2':'3','3':'3'}
def inv(ws,d0): return okd(list(ws)+[LOWC.get(d0,d0)])
DE={'m':'0','1':'2','PM':'m','P0':'1','P2':'3','3':'F4'}
def inc(ws,d0):
    if d0 in ('0','2'): return list(ws),{'0':'1','2':'3'}[d0]
    rout=rpn([],list(ws))
    if d0=='1': return list(reversed(rout)),'2'
    p=rout[0]; rest=rout[1:]
    if p in ('0','2'): return list(reversed(rest))+[{'0':'1','2':'3'}[p]],'0'
    e=DE[p]; r2=rpn([],list(reversed([e]+rest)))
    return list(reversed(r2)),'0'
A=['m','0','1','2','3','P0','P2','PM','F4']
from collections import Counter
C=Counter(); ex=[]
for n in range(1,7):
  for ws in itertools.product(A,repeat=n):
    for d0 in ('m','0','1','2','3'):
      if d0=='m' or not inv(ws,d0): continue
      v=val(list(ws)+[d0])
      maxv=val(['2']*(n+1))  # cap: value+1 <= 22..2 ?
      try: ws2,d02=inc(ws,d0)
      except Stuck as e: C[('stuck', v+1<=maxv-1)]+=1; ex.append((ws,d0,'stuck')) if len(ex)<8 else None; continue
      okv = val(ws2+[d02])==v+1 and len(ws2)==n
      good = inv(ws2,d02)
      C[(okv,good, v+1<maxv)]+=1
      if (not okv or not good) and v+1<maxv and len(ex)<15: ex.append((ws,d0,ws2,d02))
print(C); print(*ex,sep='\n')

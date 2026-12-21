exec(open('wdig2.py').read().split("ErS={d:Er[d] for d in Er}")[0])
def rl(n,f): return [1]*n+[0]+[1]*f+[0]
def er(n,f): return [0]*(f+1)+[1,1,1]+[0]*(n-2)+[1,1,1]
bad=[]
for n in range(2,9):
  for f in range(2,9):
    DEEP=rl(2,3)+[1,1,0,0]+[1]*5
    L0=rl(n,f)+DEEP
    res=sim(L0,'A',[0,0,0,0]+[1,0,1,1,0,1],lambda L,q,R: ('ok',R[:1+len(er(n,f))]) if len(L)==len(DEEP) and q=='A' else None)
    if res[0]!='ok' or res[1]!=[0]+er(n,f): bad.append((n,f,res))
print('erase bad',bad)
def btg(n,f): return [1,1]+[0]*(f-2)+[1,1,1]+[0]*(n-2)
def decg(n,f): return [1]*(n-1)+[0]+[1]*f+[0,1]
for d,(n,f) in {'m':(3,2),'0':(2,2),'1':(3,3),'2':(2,3),'3':(3,4)}.items():
    assert btg(n,f)==bt[d] and decg(n,f)==dec[d], d
CTX={'m':decg(3,2),'0':decg(2,2),'1':decg(3,3),'2':decg(2,3),'base':[1,1,0,0],'baseD':[1,0]}
from collections import defaultdict
tab=defaultdict(dict)
for n in range(2,7):
  for f in range(2,7):
    for cn,c in CTX.items():
      DEEP=c+decg(2,3)+[1,1,0,0]+[1]*8
      L0=list(DEEP); R0=btg(n,f)+[1]+[1,1]+[0,1,1,1,0,0,0]
      k=len(btg(n,f))+1
      def stop(L,q,R):
          if q=='C' and len(L)==len(L0)+k: return ('dec', ''.join(map(str,L[:k])))
          if q=='A' and len(L)<len(L0)-len(c): return ('left',)
          return None
      r=sim(L0,'C',R0,stop)
      if r[0]=='dec': r=('dec','std' if list(map(int,r[1]))==decg(n,f) else r[1])
      tab[(n,f)][cn]=r
for k,v in tab.items(): print(k,v)

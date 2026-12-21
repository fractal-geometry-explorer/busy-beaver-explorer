exec(open('/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/gen/chk.py').read().split("def rules(SA)")[0])
tm=parse(TMS['ours'])
Zb={'m':[1,1,1,0,0,0]+[1]*10,'0':[1,1,1,0,0]+[1]*10,'1':[0,1,1,1,0,0,0]+[1]*10,'2':[0,1,1,1,0,0]+[1]*10,'3':[0,0,1,1,1,0,0,0]+[1]*10}
import itertools
SENT=[0,0,0,0,1,0,1,1,0,0,0,0,0,0,0,0]
for d0 in 'm0123':
  for e in 'm0123':
    L=dec[e]+Rl['2']+Rl['0']; R=[1,1]+Zb[d0]+SENT+[0]*30; q='C'; deep=Rl['2']+Rl['0']
    out=None
    for s in range(3000):
      if q=='C' and R[:6]==[1]*6 and R[6:6+len(SENT)]==SENT and L[-len(deep):]==deep:
        out=(''.join(map(str,L[:len(L)-len(deep)])),s); break
      x=tm[(q,R[0])]
      if x is None: out='HALT'; break
      w,dd,n=x; R[0]=w
      if dd=='R': L.insert(0,R.pop(0)); R.append(0)
      else:
        if len(L)<=len(deep): out=('escL',q,''.join(map(str,R[:30]))); break
        R.insert(0,L.pop(0))
      q=n
    print('d0',d0,'e',e,out)

exec(open('/home/user/work/inv/packet2.py').read().split('import random\nrng=random.Random(21)')[0])
import random
def gv(ws,d0):
  v=0
  for x in list(ws)+[d0]: v=4*v+(2*(x[1]-2)-(x[0]-2))
  return v
rng=random.Random(4); ok=bad=0
for t in range(30):
  j=rng.randint(1,3); k=rng.randint(j+2,j+3)
  Q=[M[rng.choice('m012')] for _ in range(rng.randint(k-j+1,k-j+5))]
  ws=Q+[M['2']]*j+[M['3']]
  top,tr,w2,d2=run_even(('TL',(),ws,M['0']),2*4**k-2)
  good = list(w2[-(j+2):])==[M['2']]*(j+1)+[M['3']] and d2==M['0'] and gv(w2,d2)==4*gv(ws,M['0'])+4**(k+1)-4 and top=='TL' and tr==() and all(x in V for x in w2)
  if good: ok+=1
  else: bad+=1; print('DIFF',j,k,S(ws,M['0']),'->',fs(('done',top,tr,w2,d2)))
print('ok',ok,'bad',bad)

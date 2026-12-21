exec(open('/home/user/work/inv/packet.py').read().split('rng=random.Random(3)')[0])
def run_even(st,g):
    top,trail,ws,d0=st
    for i in range(g//2):
        r=tm_full(top,trail,ws,d0,[0,0],False); assert r[0]=='done',r
        top,trail,ws,d0=r[1:]
    r=tm_full(top,trail,ws,d0,[1]*6,False); assert r[0]=='done',r
    return r[1:]
import random
rng=random.Random(21); ok=bad=0
for t in range(30):
  k=rng.randint(1,5)
  Q=[M[rng.choice('m012')] for _ in range(rng.randint(2,8))]
  ws=Q+[M['m'],M['m']]+[M['2']]*k+[M['3']]
  top,tr,w2,d2=run_even(('TL',(),ws,M['0']),2*4**k-2)
  want=Q+[M['m'],M['0'],M['m'],M['m']]+[M['2']]*(k-1)+[M['3']]
  if list(w2)==want and d2==M['0'] and top=='TL' and tr==(): ok+=1
  else: bad+=1; print('DIFF',k,S(ws,M['0']),'->',fs(('done',top,tr,w2,d2)),'want',S(want,M['0']))
print('ok',ok,'bad',bad)

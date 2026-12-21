exec(open('/home/user/work/inv/full.py').read())
import random
M={'m':(3,2),'0':(2,2),'1':(3,3),'2':(2,3),'3':(3,4)}
V={(3,2):-1,(2,2):0,(3,3):1,(2,3):2,(3,4):3}
def wv(ws,d0):
    v=0
    for x in list(ws)+[d0]: v=4*v+V.get(x,99)
    return v
def run_gap(st,g):
    top,trail,ws,d0=st
    for i in range((g-1)//2):
        r=tm_full(top,trail,ws,d0,[0,0],False); assert r[0]=='done',r
        top,trail,ws,d0=r[1:]
    r=tm_full(top,trail,ws,d0,[0,1,1,1,1,1,1,0,0,0,0],True); assert r[0]=='done',r
    top,trail,ws,d0=r[1:]
    r=tm_full(top,trail,ws,d0,[1]*6,False); assert r[0]=='done',r
    return r[1:]
def S(ws,d0): return ''.join(N_.get(x,'<%d%d>'%x) for x in ws)+'|'+N_.get(d0,'<%d%d>'%d0)
rng=random.Random(3)
for low in ['2223','22223','0223','1m223','m23','23']:
  for k in [2,3,4]:
    X=[M[c] for c in ''.join(rng.choice('m012') for _ in range(5))]
    ws=X+[M[c] for c in low]; d0=M['0']
    top,trail,w2,d2=run_gap(('TL',(),ws,d0),2*4**k-3)
    print(low,k,S(ws,d0),'->',S(w2,d2),top)
print('--- value fit')
for t in range(12):
    k=rng.choice([2,3,4]); n=rng.randint(4,8)
    ws=[M[rng.choice('m012')] for _ in range(n)]+[M['2'],M['3']]; d0=M[rng.choice('0123')]
    top,trail,w2,d2=run_gap(('TL',(),ws,d0),2*4**k-3)
    a=wv(ws,d0); b=wv(w2,d2)
    print(k,S(ws,d0),'->',S(w2,d2),'out-4*in =',b-4*a, ' (4^(k+1)=%d)'%4**(k+1))

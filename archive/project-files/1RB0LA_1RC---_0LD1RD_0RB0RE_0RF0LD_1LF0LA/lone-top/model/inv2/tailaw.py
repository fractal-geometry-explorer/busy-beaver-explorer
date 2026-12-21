exec(open('/home/user/work/inv/packet.py').read().split("rng=random.Random(3)")[0])
import random
rng=random.Random(5)
T=[1]*9+[0]+[1]*7
for t in range(10):
    X=[M[rng.choice('m012')] for _ in range(rng.randint(3,7))]
    ws=X+[M['m'],M['m'],M['2'],M['3']]; d0=M['0']
    r=tm_full('TL',(),ws,d0,[0]*5+T,False)
    if r[0]!='done': print(S(ws,d0),r); continue
    print(S(ws,d0),'->',S(r[3],r[4]),r[1],'out-4*in',wv(r[3],r[4])-4*wv(ws,d0),'out-16in',wv(r[3],r[4])-16*wv(ws,d0))

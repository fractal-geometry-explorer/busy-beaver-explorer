import sim, itertools
from collections import Counter
D0={'0':'0100','1':'0101'}; L0={'0':'1000','1':'1010'}
C=Counter()
for k in range(1,8):
  for H in itertools.product('01',repeat=k):
    H=''.join(H); Hv=int(H,2)
    for m in range(0,6):
      for v in range(2**m if m>0 else 1):
        low=bin(v)[2:].zfill(m) if m>0 else ''
        tot=v+3; ov=tot>>m if m>0 else 3
        if m>0 and ov==0: continue
        add=3*ov
        if Hv+add>=2**k: continue   # H overflows: not this class
        for Y in ['1','11','101','1001']:
          left=Y+''.join(D0[x] for x in H)+'0110'+''.join(L0[x] for x in low)+'1101'
          s,t,mn,tape=sim.excursion(left,'111',maxsteps=10**6)
          n=len(left); after=''.join(str(tape.get(q,0)) for q in range(-n,0))
          nl=bin((v+3)%(2**m))[2:].zfill(m) if m>0 else ''
          exp=Y+''.join(D0[x] for x in bin(Hv+add)[2:].zfill(k))+'0110'+''.join(L0[x] for x in nl)+'1101'
          C[(m if m<3 else '3+',ov,s,after==exp)]+=1
for x in sorted(C.items(),key=str): print(x)

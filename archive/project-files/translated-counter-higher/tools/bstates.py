import random,sys,collections
from rounds import trace,tk
from rstat_lib import rstarts
from gfuzz2 import Inv
K=int(sys.argv[3])
random.seed(int(sys.argv[1])); N=int(sys.argv[2])
S=set(); grow=[]
n=0
while n<N:
    k=random.randint(1,12); ws=''.join(random.choice('m0123') for _ in range(k)); d0=random.choice('0123')
    if not Inv(ws,d0): continue
    n+=1
    ev=trace(tk(ws,d0))
    if ev[-1][0]!='R': continue
    for e in rstarts(ev)[1:]:
        S.add((tuple(e[2][-K:]) if K else (),e[3],len(e[2])%2))
    if n%200==0: grow.append(len(S))
print('states',len(S),'growth',grow)

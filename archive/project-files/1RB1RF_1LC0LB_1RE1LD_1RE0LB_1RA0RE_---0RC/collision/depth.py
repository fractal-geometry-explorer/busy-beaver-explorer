import sys, random, itertools
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=CYC[3][0]
W={'0':'1000','1':'1001','2':'1011','0*':'0000','1*':'0001','2*':'0011'}
from collections import Counter
dep=Counter(); worst={}
for L in range(1,8):
  for tail in itertools.product('012',repeat=L):
    if tail[0]=='1': continue
    s='0110'*2+PH[2]+''.join(W[c] for c in tail)+'1001'*8+'1'
    t=[int(c) for c in s]+[0]*40; base=20; h=0; st='E'; mx=0
    while h>=0:
        o=T[st][t[h]]; t[h],d,st=o; h+=d; mx=max(mx,h)
    dd=(mx-base)//4
    dep[dd]+=1; worst[dd]=tail
print(sorted(dep.items())); print(worst)

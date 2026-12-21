import sys, random
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=CYC[3][0]
from collections import Counter
def esend(t):
    h=0; st='E'
    while h>=0:
        o=T[st][t[h]]; assert o, 'halt'
        t[h],d,st=o; h+=d
    assert st in 'BD'
W={0:'1000',1:'1001',2:'1011'}
random.seed(3); words=Counter(); pats=Counter()
for trial in range(200):
    ds=[random.randrange(3) for _ in range(random.randint(0,6))]
    i=random.randrange(9)
    t=[int(c) for c in '0110'*2+PH[i]+''.join(W[d] for d in ds)+'1001'*40+'1']+[0]*400
    for j in range(400):
        esend(t)
        s=''.join(map(str,t[8+12:8+12+4*30]))
        ws=[s[k:k+4] for k in range(0,len(s),4)]
        for w in ws: words[w]+=1
        pat=''.join('d' if w in ('1000','1001','1011') else '['+w+']' for w in ws[:12])
        pats[pat]+=1
print(words.most_common())
for p,v in pats.most_common(25): print(v,p)

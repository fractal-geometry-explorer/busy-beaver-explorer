import sys
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=CYC[3][0]
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
W={'0':'1000','1':'1001','2':'1011'}
def walk(ph, tail, nrow=6):
    s='0110'*2+PH[ph]+''.join(W[c] for c in tail)+'1001'*nrow+'1'
    t=[int(c) for c in s]+[0]*40; base=20
    h=0; st='E'; ev=[]; prev=None
    while h>=0:
        w=(h-base)//4 if h>=base else None
        if w!=prev:
            ev.append('%s%s%s'%('w%d'%w if w is not None else 'ctr', st, '>' if (prev is None or (w is not None and (prev is None or w>prev))) else '<'))
            prev=w
        o=T[st][t[h]]; t[h],d,st=o; h+=d
    out=''.join(map(str,t[base:base+4*(len(tail)+3)]))
    return ' '.join(ev), ' '.join(DEC.get(out[k:k+4],'?') for k in range(0,len(out),4))
for ph in (2,6):
  for tail in ['0','1','2','00','10','20','11','21','12','22','110','111','112','1110']:
    e,o=walk(ph,tail); print(ph,tail,'->',o,' |',e)
print('--- with marks')
W.update({'0*':'0000','1*':'0001','2*':'0011'})
def walk2(ph, tail):
    s='0110'*2+PH[ph]+''.join(W[c] for c in tail)+'1001'*6+'1'
    t=[int(c) for c in s]+[0]*40; base=20; h=0; st='E'; n=0
    while h>=0:
        o=T[st][t[h]]
        if o is None: return 'HALT'
        t[h],d,st=o; h+=d; n+=1
        if n>10**5: return 'LONG'
    out=''.join(map(str,t[base:base+4*(len(tail)+3)]))
    return ' '.join(DEC.get(out[k:k+4],'?'+out[k:k+4]) for k in range(0,len(out),4))+' ret '+st
import itertools
for tail in [['0','1*'],['0','0*'],['0','2*'],['1','0','1*'],['1','0','0*'],['1','0','2*'],['0','1*','0'],['0','1*','2'],['2','0','1*'],['0','0','1*'],['0','2*','2']]:
    print(tail,'->',walk2(2,tail))

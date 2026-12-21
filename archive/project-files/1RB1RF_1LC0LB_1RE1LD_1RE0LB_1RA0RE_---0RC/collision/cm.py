import sys
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=CYC[3][0]
W={'0':'1000','1':'1001','2':'1011','0*':'0000','1*':'0001','2*':'0011'}
DEC={v:k for k,v in W.items()}
def send(pre, st, pos, tail):
    s=pre+''.join(W[c] for c in tail)+'1001'*6+'1'
    t=[int(c) for c in s]+[0]*40; h=pos; n=0
    while h>=0:
        o=T[st][t[h]]
        if o is None: return 'HALT'
        t[h],d,st=o; h+=d; n+=1
        if n>10**5: return 'LONG'
    b=len(pre); out=''.join(map(str,t[b:b+4*(len(tail)+2)]))
    return ' '.join(DEC.get(out[k:k+4],'?'+out[k:k+4]) for k in range(0,len(out),4))+' | ctr '+' '.join(''.join(map(str,t[b-12+4*i:b-8+4*i])) for i in range(3))+' ret '+st
for ph in range(9):
  for tail in [['0','1*'],['0','0*'],['0','2*'],['2','0','1*'],['1','0','1*']]:
    print('carry at phase',ph,tail,'->',send('1101'*2+PH[ph],'A',8,tail))

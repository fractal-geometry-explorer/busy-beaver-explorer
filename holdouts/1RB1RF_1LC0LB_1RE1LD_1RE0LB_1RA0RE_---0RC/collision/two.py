import os; HERE = os.path.dirname(os.path.abspath(__file__))
import sys
sys.path.insert(0, HERE)
exec(open(os.path.join(HERE, 'depth.py')).read().split('from collections')[0])
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
def trip(tail):
    s='0110'*2+PH[2]+''.join(W[c] for c in tail)+'1001'*8+'1'
    t=[int(c) for c in s]+[0]*40; base=20; h=0; st='E'
    while h>=0:
        o=T[st][t[h]]; t[h],d,st=o; h+=d
    out=''.join(map(str,t[base:base+4*(len(tail)+2)]))
    return ' '.join(DEC.get(out[k:k+4],'?') for k in range(0,len(out),4))
for j in range(1,4):
    for x in '01':
        for y in '012':
            tl=['2']*j+[x,y]; print(' '.join(tl),'->',trip(tl))
for tl in [['2','0*'],['2','1*'],['2','2*'],['2','2','0*'],['0','1*','1'],['2','0','1*'],['0','0*']]:
    print(' '.join(tl),'->',trip(tl))

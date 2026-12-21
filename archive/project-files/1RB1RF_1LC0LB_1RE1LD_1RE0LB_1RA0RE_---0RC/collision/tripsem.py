import sys, random, itertools
sys.path.insert(0,'/tmp/col')
from scaled import T
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC/py')
from epochproof import CYC
PH=CYC[3][0]
def esend(t):
    h=0; st='E'
    while h>=0:
        o=T[st][t[h]]; assert o, 'halt'
        t[h],d,st=o; h+=d
DEC={'1000':'0','1001':'1','1011':'2','0000':'0*','0001':'1*','0011':'2*'}
def dec(t,n=8):
    s=''.join(map(str,t[8+12:8+12+4*n])); return ' '.join(DEC.get(s[k:k+4],'?'+s[k:k+4]) for k in range(0,len(s),4))
W={0:'1000',1:'1001',2:'1011'}
# phase 2 trip on plain digit tails
print('trip at phase 2 (plain tails):')
for ds in itertools.product(range(3),repeat=3):
    t=[int(c) for c in '0110'*2+PH[2]+''.join(W[d] for d in ds)+'1001'*20+'1']+[0]*100
    b=dec(t,5); esend(t); print('   ',b,'->',dec(t,5))

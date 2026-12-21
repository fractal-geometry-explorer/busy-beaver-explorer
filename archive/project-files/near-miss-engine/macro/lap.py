import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR, tokL
def rle(ts):
    out=[];
    for t in ts:
        if out and out[-1][0]==t: out[-1][1]+=1
        else: out.append([t,1])
    return ' '.join(t if c==1 else '%s^%d'%(t,c) for t,c in out)
m=Mac(); N=int(sys.argv[1])
for it in range(N):
    if m.mode[0]=='mac':
        r=m.find()
        if r and r[0] in ('wall0','wall1'):
            print(it,r[0],'L=',rle(tokL(m.L)[::-1]),'| R=',rle(tokR(m.R)))
    m.step()

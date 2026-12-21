import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR, tokL
def build(toks):
    R=[]
    for t in toks: R+= Dw(t[1]) if t[0]=='D' else [1,0]
    return list(reversed(R))
for Lw in ([1,0,1,0,1,1],[1,1,1,0,1,1,0]):
  for pre in (['T','T','T'],['T','T','T','T','T'],['T']):
    for a in range(4):
      for b in (0,2,5):
        toks=[('T',)]*len(pre)+[('D',a),('D',b),('D',7)]
        m=Mac(); m.R=build(toks); m.L=list(reversed(Lw)); m.mode=('mac','R')
        if m.find(): continue
        m.step(); n0=m.rawsteps
        while m.mode[0]=='raw':
            m.step()
            if m.halt: break
        print(Lw,len(pre),'T D%d D%d'%(a,b),'->',m.halt or (m.mode[1],m.find()[0],''.join(map(str,reversed(m.L))),' '.join(tokR(m.R)),m.rawsteps-n0))

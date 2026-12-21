import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
from look import tokR, tokL
def run(Lw,Rtoks,maxst=100000):
    m=Mac(); m.L=list(Lw)  # outward order given -> stack: top = last
    m.L=list(reversed(Lw))
    R=[]
    for t in Rtoks: R+= (Dw(t[1]) if t[0]=='D' else [1,0])
    m.R=list(reversed(R)); m.mode=('mac','L')
    assert m.find() is None
    m.step()
    while m.mode[0]=='raw':
        m.step()
        if m.halt: return 'HALT'
    return (m.mode[1], m.find()[0], ''.join(tokL(m.L)), ' '.join(tokR(m.R)), m.rawsteps, m.D0)
for Lw in ([],[1]):
  for a in range(0,7):
    for b in range(0,5):
      for X in (('T',),('D',0),('D',3)):
        r=run(Lw,[('D',a),('D',b),X,('D',5)])
        print(Lw,'D%d D%d %s'%(a,b,X),'->',r)
    print(Lw,'D%d T'%a,'->',run(Lw,[('D',a),('T',),('D',2),('D',5)]))

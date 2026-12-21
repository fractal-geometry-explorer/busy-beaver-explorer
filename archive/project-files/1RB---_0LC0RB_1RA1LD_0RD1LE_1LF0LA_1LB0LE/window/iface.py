import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB---_0LC0RB_1RA1LD_0RD1LE_1LF0LA_1LB0LE/py')
from vx import *
F0="0011100"+"1100"*8+"0110"+"01"+"0110"*11+"0"
body=open('/tmp/w/vbody.py').read()
body=body.replace('            if i == self.ys: self.M += n; self.arr.append(n); return\n            if i > self.ys: raise Peek("V at +%d" % (i - self.ys))\n',
 '            if i >= self.ys and self.cur < self.ys:\n                self.log.append(("call",self.rnd,i-self.ys,n)); old=self.cur; self.cur=i; IV.Vreal(self,i,n); self.cur=old; return\n            self.cur=i\n')
body=body.replace('def V(self, i, n):','def V(self, i, n):\n        old=self.cur',1)
ns={}
src="from vx import *\nclass IV(VX):\n    cur=-1\n    def g(self,i):\n        if i>=self.ys and self.cur<self.ys: self.log.append(('read',self.rnd,i-self.ys,self.cur-self.ys))\n        return self.t[i] if i<len(self.t) else 0\n"+body+"\n    def Vreal(self,i,n):\n        old=self.cur\n        IV.V(self,i,n)\n"
exec(src,ns); IV=ns['IV']
E=int(sys.argv[1])
x=IV(M1); x.ys=10**9; x.log=[]; x.rnd=-1; x.start()
while x.round_no<4*E: x.round()
w=x.word(); e=0
while w.startswith('00110'): w=w[5:]; e+=1
x.ys=5*e+len(F0); x.log=[]
for j in range(4):
    x.rnd=j; x.cur=-1; x.V(0,1); x.t.insert(0,0); x.ys+=1
    while x.t and x.t[-1]==0: x.t.pop()
from itertools import groupby
for k,g in groupby(x.log,key=lambda t:t[:3]):
    g=list(g); print(k, len(g), [t[3] for t in g][:12])

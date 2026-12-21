# dump concrete config after NSTART macro steps: "CFG mode Lcells(outward) Rcells(outward)"
import sys,os
sys.path.insert(0,'/tmp/w/mac')
from macro import Mac
m=Mac(); n=int(sys.argv[1])
while not (m.mode[0]=='mac'): m.step()
i=0
while i<n or m.mode[0]!='mac': m.step(); i+=1
print('CFG',m.mode[1],''.join(map(str,reversed(m.L))),''.join(map(str,reversed(m.R))))

import subprocess,sys,random
from parseT import parseT
from tok import tk
from collections import Counter
r,ds,n=sys.argv[1],sys.argv[2],sys.argv[3]
out=subprocess.run(["./nest",r,ds,"0001",n,"1"],capture_output=True,text=True).stdout.split("\n")
for line in out:
    if not line.startswith("E"): 
        if line: print(line)
        continue
    _,nn,rr,dd,T=line.split()
    p=parseT(T)
    if p is None or len(sys.argv)>4: print(nn,rr,dd[:40],"|",p if p else "UNPARSED "+tk(T)[:200])

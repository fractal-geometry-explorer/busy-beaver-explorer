from driver import *
c=CFGS[0]; raw=c
for j in range(300):
    res,cm,c2=drive(c,maxcmds=1)
    goal=norm(c2); n=0
    while norm(raw)!=goal and n<10**5:
        raw=step(raw); n+=1
    if norm(raw)!=goal: print("MISMATCH at",j,cm); break
    c=c2
else: print("ok 300")

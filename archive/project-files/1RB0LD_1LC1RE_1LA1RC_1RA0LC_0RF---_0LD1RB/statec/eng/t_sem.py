from engine import *
import random
l=[((1,0,1,1,0),3),((1,),2)]
c=([((O,O,I,O),1)]+l,[((I,O,I,I,O,I,I,I,I,I,O,I,I,I,I,I,I,O),1)],0,'L')
target=([((O,O,I,O),1),((I,),1)]+l,[((I,O,I,I,O,I,I,I,I,I,O,I,I,I,I,I,I,O),1)],0,'L')
x=c
for i in range(124): x=step(x)
print("glider ok:",norm(x)==norm(target))
# replay chunk0 commands with raw steps
c=CFGS[0]
raw=c; steps=0
for j,cmd in enumerate(CHUNKS[0][:40]):
    c2=exec_cmd(cmd,c)
    goal=norm(c2); n=0
    while norm(raw)!=goal and n<10**6:
        raw=step(raw); n+=1
    print(j,cmd[0],n,norm(raw)==goal)
    c=c2

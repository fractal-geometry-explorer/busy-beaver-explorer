import sys,re
T={('A',0):(1,1,'B'),('A',1):(0,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(0,-1,'B'),('D',0):(1,1,'D'),('D',1):(1,-1,'E'),('E',0):(0,1,'C'),('E',1):(0,1,'A'),('F',0):(1,1,'A')}
SN='ABCDEF'
line=open(sys.argv[1]).read().splitlines()[int(sys.argv[2])]
s0,q,t=line.split(); s0=int(s0); st=SN[int(q)]; target=int(sys.argv[3])
l,r=t.split('|'); tape=[0]*50+[int(x) for x in l+r]; h=50+len(l); s=s0
while s<target: wr,d,st=T[(st,tape[h])]; tape[h]=wr; h+=d; s+=1
R=''.join(map(str,tape[h:])).rstrip('0'); L=''.join(map(str,tape[50:h]))
print(st, L[-40:], '|', R[:30])
NP=re.compile(r'((?:10)*)1001((?:01)*)001010')
for off in range(0,12):
    i=off; out=[]
    while True:
        mn=NP.match(R,i)
        if not mn: break
        out.append((len(mn.group(1))//2,len(mn.group(2))//2)); i=mn.end()
    if out: print('offset',off,R[:off],out,'rest',R[i:i+40])

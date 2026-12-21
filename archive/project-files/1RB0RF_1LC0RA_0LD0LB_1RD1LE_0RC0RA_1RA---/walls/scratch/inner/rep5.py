import sys,re
T={('A',0):(1,1,'B'),('A',1):(0,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(0,-1,'B'),('D',0):(1,1,'D'),('D',1):(1,-1,'E'),('E',0):(0,1,'C'),('E',1):(0,1,'A'),('F',0):(1,1,'A')}
SN='ABCDEF'
def comp(s): return re.sub(r'((?:10){3,}|(?:01){3,})', lambda m: f" ({m.group(1)[:2]})^{len(m.group(1))//2} ", s)
line=open(sys.argv[1]).read().splitlines()[int(sys.argv[2])]
s0,q,t=line.split(); s0=int(s0); st=SN[int(q)]
snaps=[int(x) for x in sys.argv[3].split(',')]; a,b=int(sys.argv[4]),int(sys.argv[5])
l,r=t.split('|'); tape=[0]*50+[int(x) for x in l+r]; h=50+len(l)
s=s0; i=0
while i<len(snaps):
    if s==snaps[i]:
        print(s,st,comp(''.join(map(str,tape[50+a:h]))),'|',comp(''.join(map(str,tape[h:50+b])))); i+=1
    wr,d,st2=T[(st,tape[h])]; tape[h]=wr; h+=d; st=st2; s+=1

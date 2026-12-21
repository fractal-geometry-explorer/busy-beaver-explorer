import sys,re
T={('A',0):(1,1,'B'),('A',1):(0,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(0,-1,'B'),('D',0):(1,1,'D'),('D',1):(1,-1,'E'),('E',0):(0,1,'C'),('E',1):(0,1,'A'),('F',0):(1,1,'A')}
def comp(s): return re.sub(r'((?:10){3,}|(?:01){3,})', lambda m: f" ({m.group(1)[:2]})^{len(m.group(1))//2} ", s)
s0,s1,back=map(int,sys.argv[1:4])
O=2000; tape=bytearray(6000); h=O; st='A'; hi=h; s=0
while s<s0: wr,d,st=T[(st,tape[h])]; tape[h]=wr; h+=d; s+=1; hi=max(hi,h)
armed=False
while s<s1:
    x=hi-back
    if h==x and armed:
        print(s,st,comp(''.join(map(str,tape[x-30:h]))),'|',comp(''.join(map(str,tape[h:hi+3])))); armed=False
    if h<x-5: armed=True
    wr,d,st=T[(st,tape[h])]; tape[h]=wr; h+=d; s+=1; hi=max(hi,h)

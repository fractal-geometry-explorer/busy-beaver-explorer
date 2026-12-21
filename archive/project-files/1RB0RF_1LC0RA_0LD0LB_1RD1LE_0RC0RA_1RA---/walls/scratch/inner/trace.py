import sys,re
T={('A',0):(1,1,'B'),('A',1):(0,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(0,-1,'B'),('D',0):(1,1,'D'),('D',1):(1,-1,'E'),('E',0):(0,1,'C'),('E',1):(0,1,'A'),('F',0):(1,1,'A')}
def comp(s): return re.sub(r'((?:10){3,}|(?:01){3,})', lambda m: f" ({m.group(1)[:2]})^{len(m.group(1))//2} ", s)
s0,s1,a,b=map(int,sys.argv[1:5]); MIN=int(sys.argv[5]) if len(sys.argv)>5 else 30
O=200000; tape=bytearray(400000); h=O; st='A'; lo=h; last=1
s=0
while s<s0-1:
    wr,d,st=T[(st,tape[h])]; tape[h]=wr; h+=d; s+=1
    if h<lo: lo=h
tp=[]
while s<s1:
    wr,d,st2=T[(st,tape[h])]
    if d!=last: tp.append((s,h-lo,st,'R' if last==1 else 'L', bytes(tape[lo+a:lo+b]), h))
    last=d; tape[h]=wr; h+=d; st=st2; s+=1
    if h<lo: lo=h
out=[]
for t in tp:
    if out and (abs(t[1]-out[-1][1])<MIN or out[-1][3]==t[3]):
        if out[-1][3]==t[3] and ((t[3]=='R' and t[1]>out[-1][1]) or (t[3]=='L' and t[1]<out[-1][1])): out[-1]=t
        continue
    out.append(t)
for t in out:
    print(t[0],t[1],t[2],t[3])

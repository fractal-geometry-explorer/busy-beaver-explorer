import sys,re
T={('A',0):(1,1,'B'),('A',1):(0,1,'F'),('B',0):(1,-1,'C'),('B',1):(0,1,'A'),('C',0):(0,-1,'D'),('C',1):(0,-1,'B'),('D',0):(1,1,'D'),('D',1):(1,-1,'E'),('E',0):(0,1,'C'),('E',1):(0,1,'A'),('F',0):(1,1,'A')}
SN='ABCDEF'
line=open(sys.argv[1]).read().splitlines()[int(sys.argv[2])]
s0,q,t=line.split(); s0=int(s0); st=SN[int(q)]; N=int(sys.argv[3]); MIN=int(sys.argv[4])
l,r=t.split('|'); tape=[0]*50+[int(x) for x in l+r]; h=50+len(l)
tp=[]; last=1
for s in range(N):
    wr,d,st2=T[(st,tape[h])]
    if d!=last: tp.append((s0+s,h-50,st,'R' if last==1 else 'L'))
    last=d; tape[h]=wr; h+=d; st=st2
out=[]
for x in tp:
    if out and (abs(x[1]-out[-1][1])<MIN or out[-1][3]==x[3]):
        if out[-1][3]==x[3] and ((x[3]=='R' and x[1]>out[-1][1]) or (x[3]=='L' and x[1]<out[-1][1])): out[-1]=x
        continue
    out.append(x)
for x in out: print(*x)

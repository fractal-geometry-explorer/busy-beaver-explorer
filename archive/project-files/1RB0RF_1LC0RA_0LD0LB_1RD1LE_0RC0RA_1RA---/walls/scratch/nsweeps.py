import sys
from nest import mkstart, T
a,b=int(sys.argv[1]),int(sys.argv[2]); blocks=[int(v) for v in sys.argv[3].split(',')]; c=int(sys.argv[4])
s0,s1,MIN=int(sys.argv[5]),int(sys.argv[6]),int(sys.argv[7])
left,right=mkstart(a,b,blocks,c); O=4000
tape=[0]*O+left+right+[0]*20000; h=O+len(left); st='B'; last=1; tp=[]
for s in range(s1):
    k=(st,tape[h]); wr,d,st2=T[k]
    if d!=last and s>=s0: tp.append((s,h-O,st,'R' if last==1 else 'L'))
    last=d; tape[h]=wr; h+=d; st=st2
out=[]
for t in tp:
    if out and (abs(t[1]-out[-1][1])<MIN or out[-1][3]==t[3]):
        if out[-1][3]==t[3] and ((t[3]=='R' and t[1]>out[-1][1]) or (t[3]=='L' and t[1]<out[-1][1])): out[-1]=t
        continue
    out.append(t)
for t in out: print(*t)

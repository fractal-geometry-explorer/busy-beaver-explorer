import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import T, start
par=[int(v) for v in sys.argv[1:10]]; s0=int(sys.argv[10]); s1=int(sys.argv[11]); MIN=int(sys.argv[12]) if len(sys.argv)>12 else 15
left,right=start(*par); O=4000
tape=[0]*O+left+right+[0]*8000; h=O+len(left); st='B'; last=1
tp=[]
for s in range(s1):
    k=(st,tape[h]); wr,d,st2=T[k]
    if d!=last and s>=s0: tp.append((s,h-O,st,'R' if last==1 else 'L'))
    last=d; tape[h]=wr; h+=d; st=st2
# keep turning points that are extremes of sweeps >= MIN
out=[]
for t in tp:
    if out and abs(t[1]-out[-1][1])<MIN:
        # same-direction extreme update
        if out[-1][3]==t[3] and ((t[3]=='R' and t[1]>out[-1][1]) or (t[3]=='L' and t[1]<out[-1][1])): out[-1]=t
        continue
    if out and out[-1][3]==t[3]:
        if (t[3]=='R' and t[1]>out[-1][1]) or (t[3]=='L' and t[1]<out[-1][1]): out[-1]=t
        continue
    out.append(t)
for t in out: print(*t)

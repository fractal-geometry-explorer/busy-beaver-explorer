import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import T, start, HRE
def comp(s):
    return re.sub(r'((?:10){3,}|(?:01){3,})', lambda m: f" ({m.group(1)[:2]})^{len(m.group(1))//2} ", s)
par=[int(v) for v in sys.argv[1:10]]; s0=int(sys.argv[10]); s1=int(sys.argv[11]); lo=int(sys.argv[12]); hi=int(sys.argv[13])
left,right=start(*par); O=4000
tape=[0]*O+left+right+[0]*8000; h=O+len(left); st='B'; last=1
for s in range(s1):
    k=(st,tape[h]); wr,d,st2=T[k]
    if s>=s0 and d!=last and lo<=h-O<=hi:
        print(s,st,'L->R' if d==1 else 'R->L',h-O,'|',comp(''.join(map(str,tape[O+lo-60:h])))[-100:],'^',comp(''.join(map(str,tape[h:h+60]))))
    last=d; tape[h]=wr; h+=d; st=st2

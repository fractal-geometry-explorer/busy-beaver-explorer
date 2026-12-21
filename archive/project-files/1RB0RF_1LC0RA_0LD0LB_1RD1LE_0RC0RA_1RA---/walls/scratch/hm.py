import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import T, start
HM=re.compile(r'((?:10)*)1100((?:10)*)((?:01)*)0100101$')
par=[int(v) for v in sys.argv[1:10]]; s1=int(sys.argv[10])
left,right=start(*par); O=4000
tape=[0]*O+left+right+[0]*8000; h=O+len(left); st='B'
for s in range(s1):
    if st=='A' and tape[h-7:h]==[0,1,0,0,1,0,1]:
        t=''.join(map(str,tape[O-100:h]))
        m=HM.search(t)
        if m: print(s,h-O,'n',len(m.group(1))//2,'m',len(m.group(2))//2,'B',len(m.group(3))//2, '| W tail:', t[m.start()-30:m.start()])
    k=(st,tape[h]); wr,d,st=T[k]; tape[h]=wr; h+=d

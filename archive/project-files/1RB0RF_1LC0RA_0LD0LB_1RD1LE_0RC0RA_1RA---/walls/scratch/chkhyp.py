import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import T, start
par=[10,10,40,40,0,12,40,40,300]
left,right=start(*par); O=4000
tape=[0]*O+left+right+[0]*8000; h=O+len(left); st='B'
WALLPOS=O+150
h2re=re.compile(r'11100(?:10)+01010101(?:01)*(?:01001010(?:10)+01010101(?:01)*)*$')
h3re=re.compile(r'100101(?:01)+0010101010101(?:01)*(?:010010101(?:01)+0010101010101(?:01)*)*$')
for s in range(94000):
    if s>88000 and st=='B':
        r=tape[h:h+9]
        if r==[0,0,0,1,0,1,0,1,0]:
            L=''.join(map(str,tape[WALLPOS:h]))
            if h2re.search(L): print('h2-like',s,h-O, len(L))
        if r[:3]==[0,0,0]:
            L=''.join(map(str,tape[WALLPOS:h]))
            if h3re.search(L) and h-O>900: print('h3-like',s,h-O)
    k=(st,tape[h]); wr,d,st=T[k]; tape[h]=wr; h+=d

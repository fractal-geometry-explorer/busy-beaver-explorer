import sys
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import T, start
par=[int(v) for v in sys.argv[1:10]]; snaps=set(int(v) for v in sys.argv[10].split(','))
lo,hi=int(sys.argv[11]),int(sys.argv[12])
left,right=start(*par); O=4000
tape=[0]*O+left+right+[0]*8000; h=O+len(left); st='B'
for s in range(max(snaps)+1):
    if s in snaps:
        print(s,st,h-O,''.join(map(str,tape[O+lo:h])),'['+st+']',''.join(map(str,tape[h:O+hi])))
    k=(st,tape[h]); wr,d,st=T[k]; tape[h]=wr; h+=d

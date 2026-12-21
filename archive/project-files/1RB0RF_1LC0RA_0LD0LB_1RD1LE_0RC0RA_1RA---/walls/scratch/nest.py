import sys,re
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RF_1LC0RA_0LD0LB_1RD1LE_0RC0RA_1RA---/py')
from wall_birth import T, bits
HM=re.compile(r'((?:10)*)1100((?:10)*)((?:01)*)0100101$')
def mkstart(a,b,blocks,c):
    left = bits('1 0 0' + ' 0 1' * a + ' 0 1' * 7 + ' 0' + ' 0 1' * b + ' 0 1' * 5 + ' 0 1 1')
    right = bits(''.join(' 1 0' * k + ' 0' for k in blocks) + ' 1 0' * c + ' 1')
    return left,right
if __name__=='__main__':
    a,b=int(sys.argv[1]),int(sys.argv[2]); blocks=[int(v) for v in sys.argv[3].split(',')]; c=int(sys.argv[4]); s1=int(sys.argv[5])
    left,right=mkstart(a,b,blocks,c); O=4000
    tape=[0]*O+left+right+[0]*20000; h=O+len(left); st='B'
    for s in range(s1):
        if st=='A' and tape[h-7:h]==[0,1,0,0,1,0,1]:
            t=''.join(map(str,tape[O-100:h]))
            mm=HM.search(t)
            if mm and len(mm.group(1))>0: print(s,'wall@',mm.start()+len(mm.group(1))-100,'n',len(mm.group(1))//2,'m',len(mm.group(2))//2,'B',len(mm.group(3))//2)
        k=(st,tape[h]); wr,d,st=T[k]; tape[h]=wr; h+=d

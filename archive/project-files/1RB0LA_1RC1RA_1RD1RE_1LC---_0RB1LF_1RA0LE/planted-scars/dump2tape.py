import sys
sys.path.insert(0,'/home/user/w')
import token_machine as macro
for line in open(sys.argv[1]):
    a,b=line.split('|'); a=a.split(); b=b.split()
    n,isD,nL,c,g=map(int,a[:5]); L=list(map(int,a[5:5+nL]))
    nR=int(b[0]); v=list(map(int,b[1:])); R=[(v[2*i],None if v[2*i+1]<0 else v[2*i+1]) for i in range(nR)]
    cfg=('D' if isD else 'S',L,c,None if g<0 else g,R)
    cells,h=macro.to_tape(cfg)
    print(n,h,''.join(map(str,cells)))

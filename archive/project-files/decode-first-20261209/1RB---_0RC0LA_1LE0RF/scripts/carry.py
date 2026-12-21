from sweep import sweep, cells
import re,sys
s=open('w4000.txt').read().strip().replace('[3]','1')
m=re.match(r'0(10)*',s); n=(m.end()-1)//2; c=s[m.end():]
c=c[:60]  # keep only first part (enough)
N=int(sys.argv[1])
for k in range(N):
    w='0'+'10'*3+c
    r=sweep(w)
    assert r[0]=='ok',r
    reach=r[3]-3*(1+6)  # cells into c
    w2=r[1]; m=re.match(r'0(10)*',w2); n+= (m.end()-1)//2-3; c=w2[m.end():]
    print(k+4001, n, '%3d'%(reach), r[2]-0, c[:30])

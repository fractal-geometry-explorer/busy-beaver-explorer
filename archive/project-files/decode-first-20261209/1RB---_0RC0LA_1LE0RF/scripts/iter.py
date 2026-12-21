from sweep import sweep
import re,sys
def comp(c):
    out=[];i=0
    for m in re.finditer(r'(?:10){5,}',c):
        out.append(c[i:m.start()]); out.append(' (10)^%d '%(len(m.group(0))//2)); i=m.end()
    out.append(c[i:]); return ''.join(out)
s=open('w4000.txt').read().strip().replace('[3]','1')
m=re.match(r'0(10)*',s); n=(m.end()-1)//2; c=s[m.end():]
N=int(sys.argv[1]); every=int(sys.argv[2])
for k in range(N):
    r=sweep('0'+'10'*3+c)
    assert r[0]=='ok',r
    w2=r[1]; m=re.match(r'0(10)*',w2); n+= (m.end()-1)//2-3; c=w2[m.end():]
    if k%every==0: print(k+4001,n,comp(c))

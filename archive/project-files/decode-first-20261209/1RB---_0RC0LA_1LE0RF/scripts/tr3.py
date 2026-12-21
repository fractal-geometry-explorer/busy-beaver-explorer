from sweep import sweep, T, cells
import re,sys
s=open('w4000.txt').read().strip().replace('[3]','1')
m=re.match(r'0(10)*',s); c=s[m.end():][:40]
K=int(sys.argv[1])
for k in range(K):
    r=sweep('0'+'10'*3+c); w2=r[1]; m=re.match(r'0(10)*',w2); c=w2[m.end():]
w='0'+'10'*3+c
print(w)
tape={i+1:x for i,x in enumerate(cells(w))}
h=0;st=5;lo=0;n=0;hi=max(tape)
while True:
    if n>0 and st==5 and h==lo: break
    b=tape.get(h,0)
    s=''.join(('[%s%d]'%("ABCDEF"[st],tape.get(p,0)) if p==h else str(tape.get(p,0))) for p in range(-3,60))
    print('%4d %s'%(n,s))
    wv,d,ns=T[(st,b)]; tape[h]=wv;h+=d;st=ns;n+=1; lo=min(lo,h)

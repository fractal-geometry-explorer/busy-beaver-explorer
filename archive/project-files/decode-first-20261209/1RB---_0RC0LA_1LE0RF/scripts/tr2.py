import sys
from sweep import T, cells
w=sys.argv[1]
tape={i+1:c for i,c in enumerate(cells(w))}
h=0;st=5;lo=0;n=0
hi=max(tape)
while True:
    if n>0 and st==5 and h==lo: break
    b=tape.get(h,0)
    s=''.join(('[%s%d]'%("ABCDEF"[st],tape.get(p,0)) if p==h else str(tape.get(p,0))) for p in range(-3,hi+1))
    print('%4d %s'%(n,s))
    wv,d,ns=T[(st,b)]; tape[h]=wv;h+=d;st=ns;n+=1; lo=min(lo,h)

import sys
from visit_screen import parse
tm,F,side,l,steps=sys.argv[1],sys.argv[2],sys.argv[3],int(sys.argv[4]),int(sys.argv[5])
T=parse(tm); tape=bytearray(1<<18); p=1<<17; s=0; lo=hi=p; Fi='ABCDEF'.index(F); inw=1 if side=='R' else -1
marks=set(int(steps*k/6) for k in range(1,7)); t=0; shown=0
while t<steps*2 and shown<6:
    tr=T[(s,tape[p])]
    if tr is None: print('HALT',t); break
    tape[p]=tr[0]; p+=tr[1]; s=tr[2]; lo=min(lo,p); hi=max(hi,p); t+=1
    if t>=steps*(shown+1)/6 and s==Fi:
        out=[ ''.join(str(tape[q+inw*i]) for i in range(l)) for q in range(p, (hi+1 if inw==1 else lo-1), inw*l)]
        behind=''.join(str(tape[q]) for q in (range(lo,p) if inw==1 else range(hi,p,-1)))
        print(t,'outer(len %d):'%len(behind), behind[-60:], '| inward:', ' '.join(out[:60]), '...' if len(out)>60 else '', len(out)); shown+=1

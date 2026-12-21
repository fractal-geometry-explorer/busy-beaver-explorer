import sys
from tm import parse
def modes(M):
    T=parse(M);res=[]
    for s in range(6):
        for ph in (0,1):
            tape={};p=0;st=s
            get=lambda i:tape.get(i,(i+ph)%2)
            path=[];ok=True
            for n in range(60):
                r=get(p);tr=T[(st,r)]
                if tr is None: ok=False;break
                path.append((st,r,tr[1]))
                w,d,ns=tr;tape[p]=w;p+=d;st=ns
            if ok and abs(p)>=24:
                res.append((s,ph,'R' if p>0 else 'L',sorted(set(path[8:]))))
    return res
for M in sys.argv[1:]:
    print(M)
    for r in modes(M): print('  ','ABCDEF'[r[0]],r[1],r[2],[('ABCDEF'[a],b,c) for a,b,c in r[3]])

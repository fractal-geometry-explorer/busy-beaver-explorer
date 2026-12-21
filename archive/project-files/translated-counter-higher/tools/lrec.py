import sys
from rounds import build,T,parse,view,tk
from incf import incf
def lrec(toks,steps=3000000):
    tape,L=build(toks); h=-1;q=0; lo=-L+54; out=[]
    for st in range(steps):
        b=tape.get(h,0)
        if T[(q,b)] is None: out.append(('HALT',)); return out
        w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if q==2 and tape.get(h-1)==1 and tape.get(h-2)==0:
            p=parse(tape,lo,h-2)
            if p and '?' not in view(p):
                out.append((st,view(p),''.join(str(tape.get(i,0)) for i in range(h,h+24))))
                if len(p)%2==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0: return out
    return out
if __name__=='__main__':
    ws,d0=sys.argv[1],sys.argv[2]
    for o in lrec(tk(ws,d0)): print(o)
    s=('L',ws,d0)
    for i in range(5):
        r=incf(*s)
        if not r: break
        s=(r[1],''.join(r[2]),r[3]); print('incf',s, r[0])

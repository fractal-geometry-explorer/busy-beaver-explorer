import random,sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import f248
from f248 import build,T
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(4,3)}
INV={v:k for k,v in SPT.items()}
def first(toks,steps=300000):
    tape,L=build(toks); h=-1;q=0; lo=-L+54
    for st in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if q==2 and h>0 and tape.get(h-1)==1 and tape.get(h-2)==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0:
            i=lo
            while tape.get(i,0)==1: i+=1
            i+=1; tk=[]; ok=True
            while i<h-2:
                if tape.get(i,0)!=0: ok=False;break
                i+=1;c=0
                while i<h-2 and tape.get(i,0)==1: c+=1;i+=1
                tk.append(c)
            if not ok or len(tk)%2: continue
            lab=''.join(INV.get((tk[j],tk[j+1]),'?') for j in range(0,len(tk)-1,2))
            if '?' in lab: continue
            return st,lab
def tk(ws,d0):
    t=[3]
    for d in ws+d0: t+=list(SPT[d])
    return t
random.seed(int(sys.argv[2]))
d0=sys.argv[1]
for _ in range(14):
    n=random.randint(2,6); ws=''.join(random.choice('m012') for _ in range(n))
    t=tk(ws,d0); rp=''.join(INV.get((t[i],t[i+1]),'?') for i in range(0,len(t)-1,2))
    print(ws,d0,'repair',rp,'rest',t[-1] if len(t)%2 else '-', '->', first(t))

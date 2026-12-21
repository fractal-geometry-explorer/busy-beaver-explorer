# Event trace of a frozen lone walker: erase-starts (E) until the first clean RecT (R).
import sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    from f248 import build,T
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(4,3)}
INV={v:k for k,v in SPT.items()}
def tk(ws,d0):
    t=[3]
    for d in ws+d0: t+=list(SPT[d])
    return t
def parse(tape,lo,h):
    i=lo
    while tape.get(i,0)==1: i+=1
    i+=1; tk=[]
    while i<h:
        if tape.get(i,0)!=0: return None
        i+=1;c=0
        while i<h and tape.get(i,0)==1: c+=1;i+=1
        if c==0: return None
        tk.append(c)
    return tk
def view(t):
    if len(t)%2: return 'L'+''.join(INV.get((t[j],t[j+1]),'?') for j in range(1,len(t)-1,2))
    return 'T'+''.join(INV.get((t[j],t[j+1]),'?') for j in range(0,len(t)-1,2))
def trace(toks,steps=3000000):
    tape,L=build(toks); h=-1;q=0; lo=-L+54; ev=[]; top=False
    for st in range(steps):
        b=tape.get(h,0)
        if T[(q,b)] is None: ev.append(('HALT',st)); return ev
        w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if h<=lo+60: top=True
        if top and q==0 and all(tape.get(h+k,0)==0 for k in range(4)):
            p=parse(tape,lo,h)
            if p: ev.append(('E',st,p,''.join(str(tape.get(i,0)) for i in range(h+4,h+30)))); top=False
        if q==2 and h>0 and tape.get(h-1)==1 and tape.get(h-2)==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0:
            p=parse(tape,lo,h-2)
            if p and len(p)%2==0 and '?' not in view(p):
                ev.append(('R',st,p)); return ev
    return ev
if __name__=='__main__':
    ws,d0=sys.argv[1],sys.argv[2]
    t=tk(ws,d0); print('start',view(t),t[-6:])
    for e in trace(t):
        if e[0]=='E': print(' E',e[1],view(e[2]),e[2][-6:],e[3])
        else: print(' ',e[0],e[1],view(e[2]) if len(e)>2 else '')

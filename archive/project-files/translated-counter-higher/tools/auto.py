# Bottom automaton of the frozen-walker restart: local transitions between rounds.
import random,sys,collections
from rounds import build,T,parse,view,tk
from gfuzz2 import Inv
BPOS=9
def events(toks,steps=3000000):
    tape,L=build(toks); h=-1;q=0; lo=-L+54
    ev=[('F',-1,list(toks),None)]; top=False; maxh=h; hE=None; mloc=None; hprev=-1; armed=False
    for st in range(steps):
        b=tape.get(h,0)
        if T[(q,b)] is None: return ev+[('HALT',)],maxh
        w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq; maxh=max(maxh,h)
        if h<lo+120 and not top and all(tape.get(i,0)==1 for i in range(lo,h)) : top=True; armed=False
        if top and h>=hprev-30: armed=True
        if top and q==2 and mloc is None: pass
        if mloc is not None: mloc=min(mloc,h)
        if top and armed and q==0 and all(tape.get(h+k,0)==0 for k in range(4)):
            p=parse(tape,lo,h)
            if p:
                ev.append(('E',h,p,tuple(tape.get(i,0) for i in range(h+4,BPOS)))); top=False; armed=False; hprev=h
        if q==2 and h>0 and tape.get(h-1)==1 and tape.get(h-2)==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0:
            p=parse(tape,lo,h-2)
            if p and len(p)%2==0 and '?' not in view(p):
                ev.append(('R',h,p,tuple(tape.get(i,0) for i in range(h,BPOS)))); return ev,maxh
    return ev,maxh
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2])
    MH=collections.Counter(); n=0; bad=0
    while n<N:
        k=random.randint(1,12); ws=''.join(random.choice('m0123') for _ in range(k)); d0=random.choice('0123')
        if not Inv(ws,d0): continue
        n+=1
        ev,maxh=events(tk(ws,d0)); MH[maxh]+=1
        if ev[-1][0]!='R': bad+=1
    print('max head position',sorted(MH.items()),'bad',bad)

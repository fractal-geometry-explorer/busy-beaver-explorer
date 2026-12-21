# Generate token-form local rules for the pending-carry (lone d0 = D3, x = 3) restart chain.
import io,contextlib,sys,random
with contextlib.redirect_stdout(io.StringIO()):
    from half2 import T
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2)}
INV={v:k for k,v in SPT.items()}
def toks_of(top,V):
    t=[3] if top=='L' else list(SPT[top])
    for d in V: t+=list(SPT[d])
    return t
def build(tau,right,wall=30):
    left=[1]*3+[0]+[1]*wall+[0]
    for n in tau: left+=[0]+[1]*n
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    return tape,-len(left)+4
def parse(tape,lo,h):
    i=lo
    while tape.get(i,0)==1: i+=1
    i+=1; toks=[]
    while i<h:
        if tape.get(i,0)!=0: return None
        i+=1;n=0
        while i<h and tape.get(i,0)==1: n+=1;i+=1
        if n==0: return None
        toks.append(n)
    return toks
def valid(t):
    return t and t[0]==3 and all(n in (2,3) for n in t[1:]) and len(t)>=3
def cells(tape,a,b): return [tape.get(i,0) for i in range(a,b)]
def run(tau,right,Bpos,steps=400000):
    tape,lo=build(tau,right); h=0;q=0
    ev=[('E',0,list(tau),cells(tape,4,Bpos))]; top=False; local=False; hE=0
    for st in range(1,steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if h>Bpos: raise Exception('crossed boundary')
        if h<=lo+30+3*len(ev)+3: top=True
        if top and q==2 and h==hE+2 and not local: local=True; mloc=h
        if local: mloc=min(mloc,h)
        if q==0 and all(tape.get(h+k,0)==0 for k in range(4)):
            p=parse(tape,lo,h)
            if local and p and valid(p):
                ev.append(('E',h,p,cells(tape,h+4,Bpos),mloc-hE-2)); top=False; local=False; hE=h
        if q==2 and tape.get(h-1)==1 and tape.get(h-2)==0:
            p=parse(tape,lo,h-2)
            if local and p and p[0]==3 and all(n in (2,3,4) for n in p) and len(p)%2==0 and tape.get(h,0)==0 and tape.get(h+1,0)==0 and len(p)>=len(tau):
                ev.append(('R',h,p,cells(tape,h,Bpos),mloc-hE-2)); return ev
    raise Exception('no RecT')
if __name__=='__main__':
    random.seed(1)
    for d in 'm012':
        P=''.join(random.choice('m012') for _ in range(5))
        tau=toks_of('2',P+d)
        B=[0,0,0,0]+[0,1,1,1,0,0,1,1,1]+[0]*8+[1]*7+[0]*12
        ev=run(tau,B,len(B))
        n0=len(tau)-2
        print('d',d)
        for e in ev:
            assert e[2][:n0]==tau[:n0], (e[2],tau)
            print('  ',e[0],e[1],e[2][n0:],''.join(map(str,e[3])),e[4:])

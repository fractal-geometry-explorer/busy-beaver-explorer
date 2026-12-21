import random,sys
from tm import table,rle
exec(open('half2.py').read().split('def run')[0])
def parse(tape,h):
    if not(tape.get(h,0)==0 and tape.get(h-1,0)==1 and tape.get(h-2,0)==0): return None
    i=h-3; toks=[]
    while True:
        n=0
        while tape.get(i,0)==1: n+=1;i-=1
        if n<2 or n>4: return None
        toks.append(n)
        if tape.get(i,0)!=0: return None
        i-=1
        if tape.get(i,0)==0: break
        if len(toks)>400: return None
    return toks[::-1]
DG={(3,2):'m',(2,2):'0',(3,3):'1',(2,3):'2',(3,4):'3'}
def run(ws,d0,wall,ks,steps=3*10**6,nrec=3):
    l0=[1]*3+[0]+[1]*wall
    left=l0+sp([0],[1,1,1,0])+sp(*[Rl[d] for d in ws])+sp(Rl[d0])+sp([0,0],[0,1,1,1])
    right=[0,0,0]
    for k in ks: right+=[0]*k+[1]*6
    right+=[0]*6+[1]*12+[0,0,1,1,1,1]
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    h=-1;q=0;out=[]
    for step in range(steps):
        b=tape.get(h,0);a=T[(q,b)]
        if a is None: return out+[('HALT',step)]
        w,d,nq=a;tape[h]=w;h+=d;q=nq
        if q==2:
            t=parse(tape,h)
            if t:
                # tokens outer->inner. base: lone '3' (odd count) or TDig pair
                out.append((step,h,t)); 
                if len(out)>=nrec: return out
    return out
def show(t):
    if len(t)%2==1: base='L';rest=t[1:]
    else: base='T'+DG.get((t[0],t[1]),'?');rest=t[2:]
    dg=''.join(DG.get((rest[i],rest[i+1]),'?') for i in range(0,len(rest),2))
    return base+':'+dg
if __name__=='__main__':
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    for t in range(10):
        n=random.randint(3,8); ws=[random.choice('m012') for _ in range(n)]; d0=random.choice('012')
        r=run(ws,d0,50,[30,126])
        print('X=L:'+''.join(ws)+'|'+d0,' -> ',[(s,h,show(tk)) for s,h,tk in r][:3])

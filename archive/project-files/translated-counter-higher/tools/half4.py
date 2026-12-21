from half3 import *
def rp(ws,d0):
    # spatial tokens of frozen: 3 | (a1 b1) ... (an bn) | then [0;0] ... 
    tok=[3]
    for d in list(ws)+[d0]:
        tok+=tok_of(d)
    return tok
SPT={'m':(2,3),'0':(2,2),'1':(3,3),'2':(3,2),'3':(3,4)}
def tok_of(d): return list(SPT[d])
INV={v:k for k,v in SPT.items()}
def lbl(t):
    return ''.join(INV.get((t[i],t[i+1]),'?') for i in range(0,len(t)-1,2))
def run2(ws,d0,ks,steps=20000,nrec=6):
    l0=[1]*3+[0]+[1]*50
    left=l0+sp([0],[1,1,1,0])+sp(*[Rl[d] for d in ws])+sp(Rl[d0])+sp([0,0],[0,1,1,1])
    right=[0,0,0]
    for k in ks: right+=[0]*k+[1]*6
    right+=[0]*6+[1]*12+[0,0,1,1,1,1]
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    h=-1;q=0;out=[]
    for step in range(steps):
        b=tape.get(h,0);w,d,nq=T[(q,b)];tape[h]=w;h+=d;q=nq
        if q==2:
            t=parse(tape,h)
            if t and all((t[i],t[i+1]) in INV for i in range(0,len(t)-1,2)) and len(t)%2==0:
                out.append((step,h,lbl(t),''.join(str(tape.get(i,0)) for i in range(h,h+12))))
                if len(out)>=nrec: break
    return out
if __name__=='__main__':
    import random
    random.seed(7)
    for _ in range(10):
        n=random.randint(2,6); ws=[random.choice('m012') for _ in range(n)]; d0=random.choice('m012')
        print('X',''.join(ws),d0,' repair-pred tokens', lbl(rp(ws,d0)+[3]))
        for o in run2(ws,d0,[30,126]): print('   ',o)

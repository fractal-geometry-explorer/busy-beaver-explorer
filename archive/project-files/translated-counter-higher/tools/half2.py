import random,sys
from tm import table,rle
T=table("1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA")
Rl={'m':[1,1,1,0,1,1,0],'0':[1,1,0,1,1,0],'1':[1,1,1,0,1,1,1,0],'2':[1,1,0,1,1,1,0],'3':[1,1,1,0,1,1,1,1,0]}
def sp(*chunks):  # busycoq l <* c1 <* c2 ...: each chunk's first element nearest head -> reverse
    out=[]
    for c in chunks: out+=list(reversed(c))
    return out
def run(ws,d0,wall,ks,steps=10**7):
    # lstack (d0::rev ws) (base TLone l0) = base <* Rl(ws[0]) ... <* Rl(ws[-1]) <* Rl d0 ; ws top-first
    l0=[1]*3+[0]+[1]*wall   # some prefix then wall
    left=l0+sp([0],[1,1,1,0])+sp(*[Rl[d] for d in ws])+sp(Rl[d0])+sp([0,0],[0,1,1,1])
    right=[0,0,0]
    for k in ks: right+= [0]*k+[1]*6   # S3B ks = S3B ks' ++ 0^k 1^6 : order: S3B (k::ks) = S3B ks ++ [0]^k ++ 1^6
    right+=[0]*6+[1]*12+[0,0,1,1,1,1]
    tape={}
    for i,c in enumerate(left): tape[i-len(left)]=c
    for i,c in enumerate(right): tape[i]=c
    h=-1;q=0
    for step in range(steps):
        b=tape.get(h,0);a=T[(q,b)]
        if a is None: return ('HALT',step)
        w,d,nq=a;tape[h]=w;h+=d;q=nq
        # RecT detection: state C, cells h-1=1? pattern l <* [1;0] {{C}}> : left of head: ...0,1 (1 adjacent)
        if q==2 and tape.get(h-1,0)==1 and tape.get(h-2,0)==0 and h>0:
            lo=-len(left)
            return ('RecT',step,h,rle([tape.get(i,0) for i in range(lo,h)]),rle([tape.get(i,0) for i in range(h,h+40)]))
    return ('none',)
random.seed(1)
for t in range(6):
    n=random.randint(3,8); ws=[random.choice('m012') for _ in range(n)]; d0=random.choice('012')
    r=run(ws,d0,50,[30,126])
    print(''.join(ws),d0,r[:2], r[3][-120:] if len(r)>3 else '', '|', r[4] if len(r)>4 else '')

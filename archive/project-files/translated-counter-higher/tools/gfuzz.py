import random,sys,io,contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import f248
from d3case import first,tk,SPT,INV
def rep(ws,d0):
    t=tk(ws,d0); rp=''.join(INV.get((t[i],t[i+1]),'?') for i in range(0,len(t)-1,2))
    return rp, (t[-1] if len(t)%2 else None)
if __name__=='__main__':
    random.seed(int(sys.argv[1])); N=int(sys.argv[2])
    for _ in range(N):
        n=random.randint(2,7); ws=[random.choice('m012') for _ in range(n)]
        if random.random()<0.5: ws[random.randrange(n)]='3'
        ws=''.join(ws); d0=random.choice('0123m')
        rp,last=rep(ws,d0)
        print(ws,d0,'|',rp,last,'->',first(tk(ws,d0),steps=2000000))

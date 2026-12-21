import sys, copy
ARGS=sys.argv[1:]
exec(open('rtest.py').read().split("print('real W:'")[0].replace("TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=[int(float(x)) for x in sys.argv[1:8]]","TRIALS,RSEED,GMIN,GMAX,KMAX,NPACK,MAXMAC=1,1,7,7,1,1,1"))
exec(open('ftest.py').read().split("for t in range(TR):")[0].split("rng=random.Random(RS); bad=0")[1])
digs=eval(ARGS[0]); PRE=eval(ARGS[1])
L=mkL(12,digs); R=[list(x) for x in PRE+[[1,6],[0,30]]][::-1]; s=2; h=pop1(R)
SN='ABCDEF'
def show():
    def rl(st): return ' '.join(('1' if a else '0')+('^%d'%b if b>1 else '') for a,b in st)
    return rl(L[1:])+' '+SN[s]+'['+str(h)+'] '+rl(R[::-1][:40])
lastd=None
for i in range(int(ARGS[2])):
    tt=T[(s,h)]
    w,d,nq=tt
    if d!=lastd: print(i,show())
    lastd=d
    if d==1: push(L,w,1); h=pop1(R)
    else: push(R,w,1); h=pop1(L)
    s=nq

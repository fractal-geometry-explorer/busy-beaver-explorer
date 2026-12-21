import sys, random, time; sys.path.insert(0,'/tmp/w')
from leacc import Engine, first_visit
M=sys.argv[1]; LQ=sys.argv[2]; W=sys.argv[3]; R=int(sys.argv[4]); NV=int(sys.argv[5])
E=Engine(M,LQ,W,T=16,P=2,maxst=10**8)
cfg,st=first_visit(E)
c=cfg; shapes=set(); t0=time.time()
for i in range(R):
    n=E.nxt(c)
    if n[0]!='ok': print('stop',i,n); break
    shapes.add((c[0],c[1],c[2])); c=n[1]
print('shapes',len(shapes), time.time()-t0)
random.seed(1); bad=0; nt=0
sh=sorted(shapes)
for k in range(NV):
    off,q,seps=random.choice(sh)
    cnt=tuple(random.choice([random.randint(0,6),random.randint(16,90)]) for _ in range(len(seps)-1))
    r=E.raw(off,q,seps,cnt)
    try: n=E.nxt((off,q,seps,cnt))
    except ValueError as e: n=('err',str(e)[:80])
    if r[0]=='ok' or n[0]=='ok':
        nt+=1
        if (r[0],r[1],r[2])!=(n[0],n[1],n[2]): bad+=1; print('BAD',(off,q,seps,cnt),r,n)
    elif r[0]!=n[0]: print('diff',(off,q,seps,cnt),r[0],n[0])
print('tested',nt,'bad',bad)

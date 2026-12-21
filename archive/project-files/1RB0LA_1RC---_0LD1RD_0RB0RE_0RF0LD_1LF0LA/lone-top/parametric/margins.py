import sys,time,pickle
P='/mnt/project-files/1RB0LA_1RC---_0LD1RD_0RB0RE_0RF0LD_1LF0LA/lone-top/model/inv2/'
src=open(P+'rsim2.py').read()
exec(src.split("WS=pickle")[0])
exec("def predict"+src.split("def predict")[1].split("print('===")[0])
# instrument count: record partial descents slack
DES=[]
_count=count
def count(v,n,I):
    r=_count(v,n,I)
    if r[0]=='ok' and r[2]<n: DES.append((n,r[2],I))
    return r
WS=pickle.load(open(P+'W9.pkl','rb')); W=WS[1][6:]
NR=int(sys.argv[1]); t0=time.time()
minrem=None; mindes=[]; minn=99
for k in range(1,NR+1):
    DES.clear(); STAT.clear()
    wall,Wp,fl=predict(W)
    # exhaust info
    FLAGS.clear();MM.clear();CONS[0]=0; DES.clear(); STAT.clear()
    log=run(W); e=log[-1]
    rem=e[4]; inW=e[6]<len(W)
    ns=[s[1] for s in STAT if s[0] in('odd','even')]
    nd=len(DES)
    if inW and (minrem is None or rem<minrem[0]): minrem=(rem,k)
    if ns and min(ns)<minn: minn=min(ns)
    if k%25==0 or nd or fl: print(k,'exh rem',rem if inW else 'blank','gapidx',e[6],'/',len(W),'min n at marker',min(ns) if ns else None,'partial descents',DES[:3],'flags',fl,'t=%.0f'%(time.time()-t0),flush=True)
    W=[[0,wall+19],[1,6]]+Wp
print('minrem',minrem,'min n',minn)

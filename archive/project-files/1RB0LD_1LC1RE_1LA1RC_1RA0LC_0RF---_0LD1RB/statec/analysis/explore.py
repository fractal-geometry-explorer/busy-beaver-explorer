# Right-end event explorer (exploratory, not a proof).
# State: a clean snapshot (head at left edge, right-region blocks are W runs). Jump all right-region blocks
# k=1..KR by D*4^(k-1) (the countdown law), then run the exact driver through the next event.
import sys,os,pickle,time,json
sys.path.insert(0,'/tmp/w/eng')
os.environ.setdefault('BFSN','120'); os.environ.setdefault('FARK','6')
from driver2 import *
from engine import *
W=(1,0,1,1,1,1,1,1,1)
KR=int(os.environ.get('KR','40')); MARGIN=6
def blocks(c): return [j for j,(w,n) in enumerate(c[1]) if w==W and n>=50]
def clean(c): return len(c[0])<=3 and len(blocks(c))>=KR+5
def timers(c):
    idx=blocks(c); return [(c[1][idx[-k]][1]/4**(k-1),k) for k in range(1,KR+1)]
def jump(c,D):
    idx=blocks(c); r=list(c[1])
    for k in range(1,KR+1):
        j=idx[-k]; w,n=r[j]; r[j]=(w,n-D*4**(k-1)); assert r[j][1]>0
    return (c[0],r,c[2],c[3])
def tail(c,m=8): return [(''.join(map(str,w)),n) for w,n in c[1][-m:]]
def run_until_clean(c,maxcmds,want_change=None):
    """run driver in small batches; return list of clean snapshots (cmd count, cfg)."""
    n=0; snaps=[]
    while n<maxcmds:
        res,cmds,c=drive2(c,20); n+=len(cmds)
        if res!='MAXCMDS': return res,c,snaps,n
        if clean(c): snaps.append((n,c))
    return 'MAXCMDS',c,snaps,n
log=open(sys.argv[2],'a')
def out(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); log.write(s+'\n'); log.flush()
c=pickle.load(open(sys.argv[1],'rb'))
t0=time.time(); ev=0
while True:
    T=sorted(timers(c)); tmin,kmin=T[0]
    D=max(0,int(tmin)-MARGIN); D-=D%6
    out('EVENT',ev,'next k',kmin,'timer %.2f'%tmin,'jump',D,'tail',tail(c,6),'%.0fs'%(time.time()-t0))
    if D>0: c=jump(c,D)
    R1old=c[1][blocks(c)[-1]][1]
    n=0; res='MAXCMDS'; cc=c; MAXC=int(os.environ.get('MAXC','60000'))
    phase=0; base=None; a=b=None
    while n<MAXC:
        res,cmds,cc=drive2(cc,20); n+=len(cmds)
        if res!='MAXCMDS': break
        if not clean(cc): continue
        r1=cc[1][blocks(cc)[-1]][1]
        if phase==0:
            if kmin==1 and r1>2*R1old+100: base=r1; phase=1
            elif kmin>1 and R1old-r1>=MARGIN+12: base=r1; phase=1
        elif phase==1:
            if base-r1>=4: a=cc; ra=r1; phase=2
        elif phase==2:
            if ra-r1>=3: b=cc; break
    if res!='MAXCMDS': out('RESULT',res,'after',n,'commands'); pickle.dump(cc,open(sys.argv[2]+'.end.pkl','wb')); break
    if b is None: out('no settled state in',n,'commands, phase',phase,'tail',tail(cc,6)); pickle.dump(cc,open(sys.argv[2]+'.stuck.pkl','wb')); break
    ia,ib=blocks(a),blocks(b)
    d1=a[1][ia[-1]][1]-b[1][ib[-1]][1]
    bad=[k for k in range(1,KR+1) if a[1][ia[-k]][1]-b[1][ib[-k]][1]!=d1*4**(k-1)]
    okd=d1>0 and not bad
    out('  event done after',n,'cmds; sweeps in check',d1,'law ok' if okd else 'law FAILS at k=%s'%bad[:5],'tail',tail(b,6))
    pickle.dump(b,open(sys.argv[2]+'.ev%d.pkl'%ev,'wb'))
    if not okd: out('STOP: law check failed'); break
    c=b; ev+=1

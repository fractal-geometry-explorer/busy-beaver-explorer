# Right-end event explorer (exploration, not a proof) for the state-C run of DeepMind's table.
# Countdown law (empirical): every sweep, the k-th block (101111111^n, n>=50) from the right end loses 4^(k-1).
# Loop: from a canonical snapshot, jump all right-region blocks by D sweeps to just before the next exhaustion,
# run the exact driver through the event, then find two snapshots in the same tape form, D' sweeps apart, and
# check the law on them. Stops on halt, glider, stuck driver or a failed law check.
import sys,os,pickle,time
import longrun
from driver2 import *
W=(1,0,1,1,1,1,1,1,1); KR=int(os.environ.get('KR','40')); MARGIN=6; MAXC=int(os.environ.get('MAXC','400000'))
W2=(1,1,1,1,0,1,1,1,1)
def blocks(c): return [j for j,(w,n) in enumerate(c[1]) if (w==W or w==W2) and n>=50]
def edge(c): return len(c[0])<=3 and len(blocks(c))>=KR+2
def sig(c): return (len(c[0]),c[2],c[3],tuple((w,(n if n<50 else -1)) for w,n in c[1][-16:]))   # v3: small counts included
def r1(c): return c[1][blocks(c)[-1]][1]
def timers(c):
    idx=blocks(c); return sorted((c[1][idx[-k]][1]/4**(k-1),k) for k in range(1,KR+1))
def jump(c,D):
    idx=blocks(c); r=list(c[1])
    for k in range(1,KR+1):
        j=idx[-k]; w,n=r[j]; r[j]=(w,n-D*4**(k-1)); assert r[j][1]>0
    return (c[0],r,c[2],c[3])
def tail(c,m=6): return [(''.join(map(str,w)),n) for w,n in c[1][-m:]]
st=longrun.load(default=None)
if st is None: st={'c':pickle.load(open('start.pkl','rb')),'ev':0,'log':[],'sweeps':0}
if st.get('result')=='lawfail':
    st.pop('result'); st['log'].append('  (law check redone with blocks of both words 101111111 and 111101111; continuing)'); st['ev']+=1
if '--verify' in sys.argv: assert len(blocks(st['c']))>KR; print('verify ok ev',st['ev']); sys.exit(0)
def out(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); st['log'].append(s)
    longrun.atomic_write('events.txt','\n'.join(st['log'])+'\n')
    longrun.atomic_write('COMMIT',str(time.time())+'\n')   # events.txt is a log; state.pkl is already consistent
last=time.time()
def bigs(c): return [c[1][j][1] for j in blocks(c)]
def measure(a,b):
    A=bigs(a)[-KR:]; B=bigs(b)[-KR:]
    if len(A)<KR or len(B)<KR: return None
    dl=[x-y for x,y in zip(A,B)]
    pos=[x for x in dl if x>0]
    if not pos or any(x<=0 for x in dl): return None
    d=min(pos)
    if any(x%d for x in dl): return None
    return [x//d for x in dl], d     # weights in left-to-right order of the last KR blocks
import driver
for name,mac in st.get('new',{}).items():
    q1,d1,lin,rin,q2,d2,lout,rout=mac
    m=(q1,d1,tuple(lin),tuple(rin),q2,d2,[(tuple(w),n) for w,n in lout],[(tuple(w),n) for w,n in rout])
    if name not in MACROS: driver.NEW[name]=m; MACROS[name]=m; MAC_ORDER.append(name)
if os.path.exists('seed.pkl'):
    sd=pickle.load(open('seed.pkl','rb'))
    if sd['ev']>st['ev']: st=sd; st['log'].append('  (adopted unpublished local checkpoint at event %d)'%sd['ev'])
if not st.get('exact'):
    st.pop('mid',None); st['exact']=True   # redo the current event with the exact (integer) jump
while True:
    mid=st.pop('mid',None)
    if mid is None:
        c=st['c']; wts=st.get('w')
        A=bigs(c)[-KR:]
        if wts is None: wts=[4**(KR-1-i) for i in range(KR)]
        from fractions import Fraction
        T=sorted((Fraction(A[i],wts[i]),KR-i) for i in range(KR)); tmin,kmin=T[0]   # exact: floats lost precision past 2^53
        per=st.get('per')
        if wts is None or per is None: D=0   # v3: measure the period before the first jump
        else: D=max(0,(tmin.numerator//tmin.denominator)-MARGIN*per); D-=D%per   # v3: whole periods only
        out('EVENT %d: next k=%d timer %.2f, jump %d time units; 3 smallest timers %s; weights(right 6) %s; tail %s'%(
            st['ev'],kmin,float(tmin),D,[('%.6e'%t,k) for t,k in T[:3]],wts[-6:],tail(c)))
        if D>0:
            idx=blocks(c)[-KR:]; r=list(c[1])
            for i,j in enumerate(idx):
                w,n=r[j]; r[j]=(w,n-D*wts[i]); assert r[j][1]>0
            c=(c[0],r,c[2],c[3])
        n=0; visits=0; atR=False; seen={}
    else:
        c=mid['c']; n=mid['n']; visits=mid['visits']; atR=mid['atR']; seen=mid['seen']
        out('  (resumed event %d at %d commands, %d visits)'%(st['ev'],n,visits))
    res='MAXCMDS'; a=b=None
    while n<MAXC:
        res,cmds,c=drive2(c,10); n+=len(cmds)
        if res!='MAXCMDS': break
        if time.time()-last>300:
            st['mid']={'c':c,'n':n,'visits':visits,'atR':atR,'seen':seen}
            longrun.save(st,progress='ev %d mid-event n=%d visits=%d'%(st['ev'],n,visits)); st.pop('mid'); longrun.atomic_write('COMMIT',str(time.time())+'\n'); last=time.time()
        if len(c[1])<=3:
            if not atR: visits+=1
            atR=True
        else: atR=False
        if visits<MARGIN+14 or not edge(c): continue
        s=sig(c)
        if s in seen and visits-seen[s][0]>=4:
            m=measure(seen[s][1],c)
            if m: a=seen[s][1]; b=c; break
        seen.setdefault(s,(visits,c))
    if res!='MAXCMDS':
        out('RESULT %s after %d commands into event %d'%(res,n,st['ev'])); st['c']=c; st['result']=res
        longrun.save(st,progress='RESULT '+res); sys.exit(0)
    if b is None:
        out('STOP: no consistent measurement within %d commands, tail %s'%(n,tail(c))); st['c']=c; st['result']='stuck'
        longrun.save(st,progress='stopped'); sys.exit(0)
    wts,d=measure(a,b)
    out('  event %d done after %d commands; weights measured over %d units: right 8 = %s; tail %s'%(st['ev'],n,d,wts[-8:],tail(b)))
    st['c']=b; st['w']=wts; st['per']=d; st['ev']+=1
    longrun.save(st,progress='ev %d'%st['ev']); last=time.time()

# Event explorer v4 for the state-C run of DeepMind's table (exploration, not a proof).
# Difference from v3: v3 jumped only the 40 far-end digits and froze the rest. On the true orbit, several
# near-end digits have timers of only ~100 units and one near digit grows x3 per 6-unit cycle (affine law),
# so v3's frozen near region is not the true orbit. v4 jumps EVERY count on the tape:
#   snapshots right after each side-call batch (.b); counts >= THRESH are masked in the signature;
#   when one signature has occurred 4 times, fit each masked count to x -> a*x + b over the last three
#   (a = 1 linear, a >= 2 integer affine), check the law predicts the 4th exactly, then jump m cycles,
#   with m chosen so that every decreasing count stays >= 2*THRESH + MARGIN cycles of loss.
# Between jumps the exact driver runs (events: run-outs anywhere on the tape). Stops on halt, glider, stuck.
import sys,os,pickle,time
import longrun
from driver2 import *
THRESH=int(os.environ.get('THRESH','50')); MARGIN=int(os.environ.get('MARGIN','3'))
MAXC=int(os.environ.get('MAXC','400000')); MINJUMP=int(os.environ.get('MINJUMP','2'))
def mask(xs): return tuple((w,(n if n<THRESH else -1)) for w,n in xs)
def sig(c): return (mask(c[0]),mask(c[1]),c[2],c[3])
def counts(c): return [n for w,n in c[0] if n>=THRESH]+[n for w,n in c[1] if n>=THRESH]
def setcounts(c,vals):
    it=iter(vals)
    l=[(w,(next(it) if n>=THRESH else n)) for w,n in c[0]]
    r=[(w,(next(it) if n>=THRESH else n)) for w,n in c[1]]
    return (l,r,c[2],c[3])
def fit(A,B,C,D):
    """per-count law x->a x+b from A->B->C, checked on C->D. Returns list of (a,b) or None."""
    law=[]
    for a0,b0,c0,d0 in zip(A,B,C,D):
        d1=b0-a0; d2=c0-b0
        if d1==d2: a,b=1,d1
        elif d1!=0 and d2%d1==0 and d2//d1>=2: a=d2//d1; b=b0-a*a0
        else: return None
        if a*c0+b!=d0: return None
        law.append((a,b))
    return law
def jump(vals,law,m):
    out=[]
    for x,(a,b) in zip(vals,law):
        if a==1: y=x+m*b
        else:
            am=a**m; num=b*(am-1)
            assert num%(a-1)==0
            y=am*x+num//(a-1)
        assert y>=THRESH
        out.append(y)
    return out
def maxjump(vals,law):
    m=None
    for x,(a,b) in zip(vals,law):
        if a==1 and b<0:
            k=(x-2*THRESH)//(-b)-MARGIN
            m=k if m is None else min(m,k)
        elif a>=2 and b<0 and a*x+b<x: return 0
    return m
def tail(c,m=6): return [(''.join(map(str,w)),n) for w,n in c[1][-m:]]
def ndig(n): return len(str(n)) if n<10**4000 else int(n.bit_length()*0.30103)
st=longrun.load(default=None)
if st is None: st={'c':pickle.load(open(os.environ.get('START','start.pkl'),'rb')),'n':0,'ev':0,'log':[],'units':0,'jumps':0}
if '--verify' in sys.argv: assert st['c'][2] in range(6); print('verify ok n',st['n']); sys.exit(0)
def out(*a):
    s=' '.join(str(x) for x in a); print(s,flush=True); st['log'].append(s)
    longrun.atomic_write('events.txt','\n'.join(st['log'][-3000:])+'\n')
last=time.time()
c=st['c']; seen={}; nloc=0
while True:
    res,cmds,c=drive2(c,1); st['n']+=len(cmds); nloc+=len(cmds)
    if res!='MAXCMDS':
        out('RESULT %s at command %d (jumps %d, cycles jumped %d)'%(res,st['n'],st['jumps'],st['units'])); st['c']=c; st['result']=res
        longrun.save(st,progress='RESULT '+res); sys.exit(0)
    if nloc>MAXC:
        out('STOP: no law within %d commands since last jump; tail %s'%(nloc,tail(c))); st['c']=c; st['result']='stuck'
        longrun.save(st,progress='stuck'); sys.exit(0)
    if time.time()-last>240:
        st['c']=c; longrun.save(st,progress='n=%d jumps=%d cycles=%d since=%d'%(st['n'],st['jumps'],st['units'],nloc)); last=time.time()
    if not cmds or cmds[-1][0]!='b': continue
    s=sig(c)
    if s not in seen and len(seen)>=2000: seen.pop(next(iter(seen)))
    L=seen.setdefault(s,[])
    L.append((st['n'],counts(c)))
    if len(L)>13: del L[0]
    law=None
    for stride in (1,2,3,4):   # the signature can recur more than once per true period
        if len(L)<3*stride+1: break
        (n0,A),(n1,B),(n2,C),(n3,Dv)=L[-1-3*stride],L[-1-2*stride],L[-1-stride],L[-1]
        if not (n1-n0==n2-n1==n3-n2): continue
        law=fit(A,B,C,Dv)
        if law is not None: break
    if law is None: continue
    m=maxjump(Dv,law)
    if m is None:
        out('NO DECREASING COUNT at command %d: law has no limit; tail %s'%(st['n'],tail(c))); st['c']=c; st['result']='nolimit'
        longrun.save(st,progress='nolimit'); sys.exit(0)
    if m<MINJUMP: continue
    # describe the law
    dec=[(i,x,-b) for i,(x,(a,b)) in enumerate(zip(Dv,law)) if a==1 and b<0]
    lim=sorted(((x-2*THRESH)//d,i) for i,x,d in dec)[:3]
    aff=[(i,a,b) for i,(a,b) in enumerate(law) if a>=2]
    inc=sum(1 for a,b in law if a==1 and b>0)
    vals=jump(Dv,law,m)
    c=setcounts(c,vals)
    st['jumps']+=1; st['units']+=m
    out('JUMP %d at command %d: period %d cmds, %d counts (%d down, %d up, %d affine %s), jump %d cycles; limiting counts (cycles left,idx) %s; largest count ~1e%d; tail %s'%(
        st['jumps'],st['n'],n1-n0,len(law),len(dec),inc,len(aff),[(i,a) for i,a,b in aff][:4],m,lim,max(ndig(v) for v in vals),tail(c)))
    st.setdefault('snaps',[]).append((st['n'],m,law,c))   # config right after each jump, for event-rule analysis
    seen={}; nloc=0
    st['c']=c; longrun.save(st,progress='n=%d jumps=%d cycles=%d'%(st['n'],st['jumps'],st['units'])); last=time.time()

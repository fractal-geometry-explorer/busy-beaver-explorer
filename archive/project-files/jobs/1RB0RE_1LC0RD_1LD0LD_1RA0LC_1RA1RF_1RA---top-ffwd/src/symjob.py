# longrun job: accelerated top-region simulation of T started from A or D, with exact-oracle fallback.
# Stops (exit 0) when the exact oracle halts; checkpoint = pickle (it,a,b,n,prev_state) in $LR_CKPT/state.pkl
import sys,os,time,pickle,hashlib
sys.path.insert(0,'.')
import longrun
from fastabs import fstep_fb
from absrle import oracle, fmtI
from tparse import parse_tokens
M=sys.argv[1]; TB=int(sys.argv[2]); H=2**int(sys.argv[3])
TH=2**TB
def trim(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return it[:i]+[(1,H,H)]
    return it
def init():
    from counter import first_K, drive, build
    st,s0,k0=first_K(M); cnt=[0]; got=[None]
    def lg(steps,sweeps,state,why,pre):
        cnt[0]+=1
        if cnt[0]>=5000: got[0]=parse_tokens(build(*state)); return False
        return True
    drive(st,s0,k0,lg)
    it,a,b=got[0]
    return {'it':trim(it),'a':a,'b':b,'n':0,'result':None,'oracle_steps':0}
S=longrun.load(default=None)
if S is None: S=init()
def digest(S): return hashlib.sha256(repr((S['it'],S['a'],S['b'])).encode()).hexdigest()[:12]
last=time.time()
while True:
    st=(S['it'],S['a'],S['b'])
    try: x,aa,bb,r,k=fstep_fb(*st)
    except RuntimeError as e:
        # confirm with exact oracle sweeps from the pre-step state
        s=st; halted=False
        for q in range(2000000):
            res=oracle(*s)
            if res=='HALT': halted=True; break
            s=parse_tokens(res)
        S['result']={'event':str(e),'n':S['n'],'exact_halt':halted,'sweeps':q,'state':st}
        longrun.save(S,progress='DONE n=%d exact_halt=%s'%(S['n'],halted))
        sys.exit(0)
    if r.startswith('oracle'): S['oracle_steps']+=1
    x=trim(x)
    if aa<H: aa=H+aa%2
    if bb<H: bb=H+bb%2
    S['it'],S['a'],S['b']=x,aa,bb; S['n']+=1
    if time.time()-last>240:
        longrun.save(S,progress='n=%d items=%d oracle_steps=%d top=%s digest=%s'%(S['n'],len(x),S['oracle_steps'],fmtI(x[:5],0,0)[:80],digest(S)))
        last=time.time()

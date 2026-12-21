"""Exact deep hunt for a base-4 wall counter (longrun job program).
usage: hunt.py m1|m2 START.json TARGET_OVERFLOWS [--verify]
State and records in $LR_CKPT/state.pkl (via longrun.save).  The run is the event engine (eng1/eng2) with period
jumps (driver.py): plain sweeps in closed form, every other sweep an exact digits.py sweep."""
import sys, time, json, math, importlib
sys.set_int_max_str_digits(0)
import longrun
from driver import Run
which=sys.argv[1]; start=sys.argv[2]; TARGET=int(float(sys.argv[3]))
E=importlib.import_module('eng1' if which=='m1' else 'eng2')
CW='S3' if which=='m1' else 'W3'
MARK=('S',0)
def lg(x): return x.bit_length()*0.30102999566 if x>0 else 0
def fresh():
    js=json.load(open(start))
    return {'D':[(w,int(r)) for w,r in js['digits']],'L':int(js['last']),'end':js['end'],'T':int(js['steps']),
            'sw':int(js['sweeps']),'events':0,'ovf':0,'deaths':{},'k1':[],'minrzK1':None,'topdeaths':[],
            'pjumps':0,'pperiods':0,'start':start,'maxdigits':0,'halt':None}
st=longrun.load(default=None)
if st is None: st=fresh()
if '--verify' in sys.argv:
    ok=all((w in E.S.shapes) and r>=0 for w,r in st['D']) and st['L']>=0
    print('verify', ok, 'steps 1e%.1f'%lg(st['T']), len(st['D']),'digits'); sys.exit(0 if ok else 1)
R=Run(E,st['D'],st['L'],st['end'],st['T'],st['sw'])
def prog():
    return ('%s steps~10^%.1f sweeps~10^%.1f digits %d events %d overflows %d periodjumps %d minrzK1 %s top %s' %
        (which, lg(R.T), lg(R.sw), len(R.D), st['events'], st['ovf'], st['pjumps'],
         st['minrzK1'] if st['minrzK1'] is None or st['minrzK1']<10**20 else '~10^%d'%int(lg(st['minrzK1'])),
         ' '.join('[%s]%s'%(r if r<10**12 else '~1e%d'%int(lg(r)),w) for w,r in R.D[:5])))
def sync():
    st.update(D=R.D,L=R.L,end=R.end,T=R.T,sw=R.sw); st['pjumps']+=R.pjumps; st['pperiods']+=R.pjump_periods
    R.pjumps=0; R.pjump_periods=0
PE=float(__import__('os').environ.get('PE','120'))
last=time.time()
while st['ovf']<TARGET:
    ev0=R.events
    r=R.step()
    if R.events==ev0+1:
        pre=R.pre[0]; n=len(pre); j=0
        while j<n and pre[n-1-j][0]==CW: j+=1
        si=n-1-j
        if si>=0 and pre[si][1]==0 and pre[si][0] in ('S1','W1') and si>=1:
            y=pre[si-1][0]; z=pre[si+1] if si+1<len(pre) else ('last',R.pre[1])
            key=y+'|'+pre[si][0]
            st['deaths'][key]=st['deaths'].get(key,0)+1
            if which=='m1' and y=='S1':
                rz=z[1]
                if len(st['k1'])<5000: st['k1'].append([round(lg(R.T),2), rz if rz<10**15 else '~1e%d'%int(lg(rz)), si])
                if st['minrzK1'] is None or rz<st['minrzK1']: st['minrzK1']=rz
        if len(R.D)<len(pre):
            # first index where the lists differ: the place of the merge
            p=0
            while p<len(R.D) and R.D[p]==pre[p]: p+=1
            if p<=24 and len(st['topdeaths'])<20000:
                st['topdeaths'].append([st['ovf'], p, ' '.join('[%s]%s'%(r if r<10**9 else 'B',w) for w,r in pre[max(0,p-1):p+3]), round(lg(R.T),2)])
        if which=='m1':
            if si==0 or (si==1 and pre[1][0]=='S'): st['ovf']+=1
        else:
            if sum(1 for w,_ in R.D if w=='U')>sum(1 for w,_ in pre if w=='U')+1: st['ovf']+=1
    st['events']+=R.events-ev0
    st['maxdigits']=max(st['maxdigits'],len(R.D))
    if r:
        sync(); st['halt']=[str(x)[:300] for x in r]
        longrun.save(st, progress='STOP '+r[0]+' '+prog()); print('STOP',r[0],prog()); sys.exit(0)
    if time.time()-last>PE:
        sync(); longrun.save(st, progress=prog()); last=time.time(); print(prog(), flush=True)
sync(); longrun.save(st, progress='DONE '+prog()); print('DONE', prog())

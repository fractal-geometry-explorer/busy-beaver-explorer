#!/usr/bin/env python3
"""Long-run driver: iterate the hybrid cycle map of 1RB0LA_1RC---_0LD1RD_0RA0RE_0RF1RC_1LF0LA from the last restart
of the 6e9-macro-step dump (restart index 89). State and log live in $LR_CKPT (longrun contract)."""
import sys, time, pickle, os, json, glob, zlib
from h import *; import hyb, model
from sp import SP, pack, run
CK=os.environ.get('LR_CKPT','ckpt'); os.makedirs(CK,exist_ok=True)
SF=os.path.join(CK,'far_state.pkl'); LF=os.path.join(CK,'far_log.jsonl')
DEAD=float(os.environ.get('LR_DEADLINE',time.time()+3600))-300   # the last save of a long tape takes minutes
class ZOut:                      # pickle straight into a zlib stream: the pickled state (several GB) never sits in memory
    def __init__(s,f): s.f=f; s.c=zlib.compressobj(6)
    def write(s,b): s.f.write(s.c.compress(b)); return len(b)
    def close(s): s.f.write(s.c.flush())
class ZIn:
    def __init__(s,f): s.f=f; s.d=zlib.decompressobj(); s.buf=bytearray(); s.p=0; s.eof=False
    def fill(s,n):                  # make n bytes available behind the read position, if the stream has them
        while len(s.buf)-s.p<n and not s.eof:
            if s.p>(1<<22): del s.buf[:s.p]; s.p=0
            c=s.f.read(1<<20)
            if not c: s.buf+=s.d.flush(); s.eof=True
            else: s.buf+=s.d.decompress(c)
    def read(s,n=-1):
        if n<0: n=1<<62
        s.fill(n); out=bytes(s.buf[s.p:s.p+n]); s.p+=len(out); return out
    def readinto(s,b):
        n=len(b); s.fill(n); k=min(n,len(s.buf)-s.p); b[:k]=s.buf[s.p:s.p+k]; s.p+=k; return k
    def readline(s):
        while True:
            i=s.buf.find(b'\n',s.p)
            if i>=0 or s.eof: break
            s.fill(len(s.buf)-s.p+1)
        i=len(s.buf) if i<0 else i+1
        out=bytes(s.buf[s.p:i]); s.p=i; return out
def load():
    if os.path.exists(SF+'.z'):
        with open(SF+'.z','rb') as f: return pickle.load(ZIn(f))
    if os.path.exists(SF): return pickle.load(open(SF,'rb'))      # older, uncompressed checkpoints
    g=parse(open(os.path.join(HERE,'seed_restart.txt')).read().split(' R: ')[1]); g[0][1]+=1
    return dict(k=89,r=g,log=[])
def save(S):
    tmp=SF+'.tmp'
    with open(tmp,'wb') as f: z=ZOut(f); pickle.dump(S,z,protocol=4); z.close()
    os.replace(tmp,SF+'.z')      # the tape's big numbers compress about 300-fold
    if os.path.exists(SF): os.remove(SF)
    tmp=LF+'.tmp'; open(tmp,'w').write(json.dumps(dict(summary_of_ordinary_cycles=S.get('agg')))+'\n'+''.join(json.dumps(x)+'\n' for x in S['log'])); os.replace(tmp,LF)
    for f in glob.glob(os.path.join(CK,'sim_*')):
        if not os.path.basename(f).startswith('sim_%d.'%(S['k']+1)): os.remove(f)
if '--check' in sys.argv:
    S=load(); assert isinstance(S['k'],int) and S['r'] and S['r'][0][0]==0; print('ok, at restart',S['k'],'log',len(S['log'])); sys.exit(0)
def short(x):                    # numbers beyond 60 digits are logged by their size only
    if isinstance(x,SP): return '~2^%d'%x.bit_length()
    return str(x) if not isinstance(x,int) or abs(x)<10**60 else '~2^%d'%x.bit_length()
S=load(); lastsave=time.time()
# The log keeps full entries only for notable cycles (merges, climbs to level 10,000 or more, failures); ordinary
# cycles are folded into S['agg']: their number and, per kind of side condition, the smallest margin seen with
# its level and cycle. (A full entry per cycle outgrew the checkpoint limit near one million cycles.)
def mval(x): return int(x) if x.lstrip('-').isdigit() else float('inf')
def notable(e): return e['how']!='model' or (e.get('peak') or 0)>=10000
def fold(e):
    A=S.setdefault('agg',dict(cycles=0,mins={},last=None)); A['cycles']+=1; A['last']=e['cycle']
    for k,(v,lev) in e.get('mins',{}).items():
        if k not in A['mins'] or mval(v)<mval(A['mins'][k][0]): A['mins'][k]=[v,lev,e['cycle']]
if any(not notable(e) for e in S['log']):
    old=S['log']; S['log']=[]
    for e in old: (S['log'].append(e) if notable(e) else fold(e))
    del old
B=[run(a,pack(b)) for a,b in reversed(S['r'])]; S['r']=None         # the tape far end first: model cycles change only its near end (model.cycle_rev)
def save_state():
    S['r']=B[::-1]; save(S); S['r']=None
savesecs=0
while time.time()<DEAD:
    model.LOG=[]; info={}; t1=time.time(); k=S['k']
    try:
        try: model.cycle_rev(B); how='model'
        except model.Arrive as a:
            # a merge gets the old tape's memory: the state is saved, the tape handed over and emptied by hyb.cycle;
            # if the merge stops (deadline, failure) the saved state is what the next chunk starts from
            save_state(); lastsave=time.time(); r=B[::-1]; B=None
            r2,how=hyb.cycle(r,info,ck=os.path.join(CK,'sim_%d'%(k+1)),deadline=DEAD,arr=a,own=True); B=r2[::-1]; del r2,r
    except Deadline: print('deadline inside cycle',k+1,flush=True); break
    except model.Fail as e:
        print('cycle',k+1,'FAIL',e,flush=True)
        if B is None: S=load()
        S['log'].append(dict(cycle=k+1,how='FAIL',why=str(e)))
        if B is None: save(S)
        else: save_state()
        sys.exit(0)
    ev={}
    for e in model.LOG:
        m=e[-1]
        if m is not None and (e[0] not in ev or m<ev[e[0]][0]): ev[e[0]]=(m,e[1])
    d=[x for x in model.LOG if x[0]=='death']
    ent=(dict(cycle=k+1,how=how,runs=len(B),peak=d[0][1] if d else None,death_gap=short(d[0][2]) if d and d[0][2] is not None else None,
        mins={a:[short(b[0]),b[1]] for a,b in ev.items()},merge={a:(short(b) if isinstance(b,(int,SP)) and not isinstance(b,bool) and b>10**15 else b) for a,b in info.items()},secs=round(time.time()-t1,1)))
    (S['log'].append(ent) if notable(ent) else fold(ent))
    S['k']=k+1
    if how!='model' or time.time()-lastsave>max(120,min(900,12*savesecs)):      # a save of a long tape takes a minute:
        t2=time.time(); save_state(); lastsave=time.time(); savesecs=lastsave-t2  # keep saving under a tenth of the time
        print('restart',S['k'],how,'runs',len(B),{a:b for a,b in info.items() if a!='wall'},flush=True)
if B is not None: save_state(); print('saved at restart',S['k'])
else: print('stopped inside the merge after restart',S['k'],'(state on disk is the one before it)')
while True: time.sleep(5)      # chunk over: wait for the wrapper to stop us (state is saved)

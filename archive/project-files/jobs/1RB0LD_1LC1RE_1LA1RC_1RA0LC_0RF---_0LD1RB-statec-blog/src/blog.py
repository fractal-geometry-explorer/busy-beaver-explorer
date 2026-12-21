# Log every .b (side-call batch) on the true state-C orbit: front block k, digit list changes, call series.
# Data for a closed form of the whole tape (research toward a halting proof). Approximate log; exact replay from start.pkl.
import sys,os,pickle,time,math,gzip
import longrun
from driver2 import *
def L(x): return x if x<10**15 else 'e%.9f'%math.log10(x)
st=longrun.load(default=None)
if st is None: st={'c':pickle.load(open('start.pkl','rb')),'n':0,'nb':0,'prev':None,'part':0}
if '--verify' in sys.argv: print('ok',st['n'],st['nb']); sys.exit(0)
c=st['c']; buf=[]; last=time.time()
def flush():
    global buf
    if not buf: return
    name=os.path.join(os.environ.get('LR_CKPT','.'),'log%05d.txt.gz'%st['part']); st['part']+=1
    with gzip.open(name+'.tmp','wt') as f: f.write('\n'.join(buf)+'\n')
    os.replace(name+'.tmp',name); buf=[]
while True:
    r=try_b(c)
    if r:
        zl,zr,_,_=qk('R',c); k=count_W(zr); r0=remove_exact(W,k,zr) if k else zr; xs=parse_digits(r0)
        ts=r[0][2][0][0][0] if r[0][0]=='b' else []
        prev=st['prev']; ch=[]
        if prev is not None:
            m=max(len(xs),len(prev))   # aligned at the far end: j = position counted from the last digit
            for j in range(m):
                a=prev[-1-j] if j<len(prev) else None; b=xs[-1-j] if j<len(xs) else None
                if a!=b: ch.append((j,None if b is None else (b[0],L(b[1]))))
        buf.append(repr((st['n'],st['nb'],L(k),len(xs),len(ts),L(ts[0]) if ts else 0,L(sum(ts)) if ts else 0,ch[:40],len(ch))))
        st['prev']=xs; st['nb']+=1; c=r[1]; st['n']+=1
    else:
        res,cmds,c=drive2(c,1); st['n']+=len(cmds)
        if res!='MAXCMDS':
            buf.append('RESULT '+res); st['c']=c; flush(); longrun.save(st,progress='RESULT '+res); longrun.atomic_write('COMMIT',str(time.time())); sys.exit(0)
    if time.time()-last>int(os.environ.get('SAVE','300')):
        st['c']=c; flush(); longrun.save(st,progress='n=%d nb=%d'%(st['n'],st['nb'])); longrun.atomic_write('COMMIT',str(time.time())); last=time.time()

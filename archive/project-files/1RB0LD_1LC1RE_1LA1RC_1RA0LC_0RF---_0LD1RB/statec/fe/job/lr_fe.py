# longrun driver for fe (exact accelerated run of DeepMind's table started in state C)
import os, subprocess, time, json, shutil, hashlib
ck=os.environ.get('LR_CKPT','ckpt'); os.makedirs(ck,exist_ok=True)
st=os.path.join(ck,'state.ck'); lg=os.path.join(ck,'log.json')
deadline=float(os.environ.get('LR_DEADLINE',time.time()+600))
if not os.path.exists(st): shutil.copy('seed.ck',st)
log=json.load(open(lg)) if os.path.exists(lg) else {'segments':[], 'cpu_s':0.0}
def far_tail(fn,m=10):
    L=open(fn).read().split('\n'); i=[k for k,x in enumerate(L) if x.startswith('R ')][0]; n=int(L[i].split()[1])
    items=[(w,int(c,16)) for w,c in (x.split() for x in L[i+1:i+1+n])]
    return [(w,c) for w,c in items[:m]]   # bottom first = far end first
def atomic(fn,data):
    tmp=fn+'.tmp'; open(tmp,'w').write(data); os.replace(tmp,fn)
seg=float(os.environ.get('FE_SEG','240'))
while time.time()+seg+90 < deadline:
    t0=time.time()
    r=subprocess.run(['./fe','run',st,str(seg)],capture_output=True,text=True)
    dt=time.time()-t0; log['cpu_s']+=dt
    tail=far_tail(st)
    big=[c for w,c in tail if c>1000][:4]
    log['segments'].append({'t':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'rc':r.returncode,'sec':round(dt,1),'far':[(w,str(c)) for w,c in tail],'out':r.stdout.strip().split('\n')[:3]})
    log['segments']=log['segments'][-5000:]
    atomic(lg,json.dumps(log))
    h=hashlib.sha256(open(st,'rb').read()).hexdigest()[:12]
    atomic(os.path.join(ck,'PROGRESS'),'cpu %.0fs far blocks %s sha %s\n'%(log['cpu_s'],big,h))
    if r.returncode in (10,11):
        atomic(os.path.join(ck,'RESULT.txt'),('HALT' if r.returncode==10 else 'GLIDER')+'\n'+r.stdout)
        print('RESULT',r.returncode); raise SystemExit(0)
    if r.returncode!=0:
        print('fe failed',r.returncode,r.stdout,r.stderr); raise SystemExit(2)
raise SystemExit(10)

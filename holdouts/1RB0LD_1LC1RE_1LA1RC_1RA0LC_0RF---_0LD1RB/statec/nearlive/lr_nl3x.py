# longrun wrapper for nl3 (sparse numbers, local rebuilds) (lazy digit-list replay of the state-C true orbit; near-end liveness, item 2)
# The checkpoint is state.st.gz (gzip of nl2's text state), plus cpu.txt, last.txt, hist.txt (one line per segment).
import os,subprocess,sys,time,shutil,gzip
ck=os.environ['LR_CKPT']; gz=os.path.join(ck,'state.st.gz'); dl=float(os.environ.get('LR_DEADLINE',time.time()+6000))
SEED='/mnt/project-files/jobs/1RB0LD_1LC1RE_1LA1RC_1RA0LC_0RF---_0LD1RB-statec-nearlive-v1/src/seed.ck'
work='/tmp/nl3work_%d'%os.getpid(); os.makedirs(work,exist_ok=True); st=os.path.join(work,'state.st')
if os.path.exists(gz):
    with gzip.open(gz,'rb') as f, open(st,'wb') as g: shutil.copyfileobj(f,g)
    src=st
else: src=SEED
env=dict(os.environ); env.update(IX='0',KSOFF='1',FKEEP='12',FMAX='24',FMIN='4',BUF='128',SLACK='56')
SEGMAX=float(os.environ.get('SEG','600')); tot=0   # long segments: every save and load rewrites all exact counts
tf=os.path.join(ck,'cpu.txt')
if os.path.exists(tf): tot=float(open(tf).read())
def put(name,data,mode='w'):
    p=os.path.join(ck,name)
    if mode=='a':
        old=open(p).read() if os.path.exists(p) else ''
        data=old+data
    with open(p+'.tmp','w') as f: f.write(data)
    os.rename(p+'.tmp',p)
while True:
    t0=time.time()
    left=dl-time.time()-90
    if left<150: time.sleep(3600)
    SEG=str(int(min(SEGMAX,left)))
    r=subprocess.run([os.path.abspath('./nl3'),src,st,SEG],capture_output=True,text=True,env=env,cwd=work)
    tot+=time.time()-t0
    out=r.stdout.strip().replace('\n',' | ')
    if r.returncode in (0,10,11):
        with open(st,'rb') as f, gzip.open(gz+'.tmp','wb',compresslevel=6) as g: shutil.copyfileobj(f,g)
        os.rename(gz+'.tmp',gz); src=st
        if os.path.getsize(gz)>230e6: put('PROGRESS','waiting: state file reached 230 MB, stopped by the wrapper\n'); print('state too large'); sys.exit(3)
        put('cpu.txt',str(tot)+'\n'); put('last.txt',out+'\n'); put('hist.txt','%.0f %s\n'%(tot,out),'a'); put('PROGRESS','cpu %.0fs %s\n'%(tot,out[-330:]))
    if r.returncode in (10,11):
        fin=os.path.join(work,'nl_final.ck')
        if os.path.exists(fin):
            with open(fin,'rb') as f, gzip.open(os.path.join(ck,'final.ck.gz'),'wb',compresslevel=6) as g: shutil.copyfileobj(f,g)
        put('RESULT',('HALT' if r.returncode==10 else 'GLIDER')+' '+out+'\n'); sys.exit(0)
    if r.returncode!=0: print(r.stdout[-3000:],r.stderr[-3000:]); sys.exit(2)


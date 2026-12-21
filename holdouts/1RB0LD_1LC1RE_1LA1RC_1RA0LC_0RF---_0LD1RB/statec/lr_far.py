# longrun wrapper: far-segment-alone replay of DeepMind's table from state C (see README in the job folder)
import os,sys,time,json,shutil,hashlib,subprocess
import drive
ck=os.environ.get('LR_CKPT','ckpt'); os.makedirs(ck,exist_ok=True)
st=os.path.join(ck,'state.ck'); lg=os.path.join(ck,'log.json')
deadline=float(os.environ.get('LR_DEADLINE',time.time()+600))
if not os.path.exists(st): shutil.copy('seed.ck',st)
log=json.load(open(lg)) if os.path.exists(lg) else {'segments':[],'restarts':0,'cpu_s':0.0}
def atomic(fn,data):
    open(fn+'.tmp','w').write(data); os.replace(fn+'.tmp',fn)
SEG=os.environ.get('SEG','2'); last=time.time()
while time.time()+60<deadline:
    q,L,R=drive.readck(st)
    cells=''.join(w*c for w,c in L) if all(c<300 for w,c in L) else 'X'
    if not(q.startswith('q 3 1') and cells[:11]=='10010101010' and '1' not in cells[11:]):
        print('not at a batch point',q,len(L)); sys.exit(2)
    R2,ic=drive.recut(R)
    tmp=os.path.join(ck,'.work.ck'); drive.writeck(tmp,R2,'recut')
    t0=time.time()
    r=subprocess.run(['./fe','run',tmp,SEG],capture_output=True,text=True,env=dict(os.environ,STOPATB='1'))
    log['cpu_s']+=time.time()-t0; log['restarts']+=1
    if r.returncode in (10,11):
        shutil.copy(tmp,os.path.join(ck,'final.ck'))
        q,L,R=drive.readck(tmp)
        bigL=[(w,c) for w,c in L if c>=drive.CUT]
        atomic(os.path.join(ck,'RESULT.txt'),('HALT' if r.returncode==10 else 'GLIDER')+'\nhead right of the cut digit: %s\nL items %d, R items %d\nfar R: %s\n%s'%(bool(bigL),len(L),len(R),drive.far(R,12),r.stdout))
        log['segments'].append({'t':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'rc':r.returncode,'far':[str(x) for x in drive.far(R)]})
        atomic(lg,json.dumps(log)); print('RESULT',r.returncode); sys.exit(0)
    if r.returncode!=0: print('fe failed',r.returncode,r.stdout,r.stderr); sys.exit(2)
    os.replace(tmp,st)
    if time.time()-last>120:
        q,L,R=drive.readck(st)
        log['segments'].append({'t':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'far':[str(x) for x in drive.far(R,10)],'R':len(R)})
        log['segments']=log['segments'][-5000:]
        atomic(lg,json.dumps(log))
        atomic(os.path.join(ck,'PROGRESS'),'restarts %d cpu %.0fs far %s\n'%(log['restarts'],log['cpu_s'],drive.far(R,5)))
        last=time.time()
q,L,R=drive.readck(st)
log['segments'].append({'t':time.strftime('%Y-%m-%dT%H:%M:%SZ',time.gmtime()),'far':[str(x) for x in drive.far(R,10)],'R':len(R)})
atomic(lg,json.dumps(log))
sys.exit(10)

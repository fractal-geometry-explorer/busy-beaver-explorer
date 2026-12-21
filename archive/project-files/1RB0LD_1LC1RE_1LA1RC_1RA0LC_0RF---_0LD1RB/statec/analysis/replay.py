import sys,json,glob,pickle,time
sys.path.insert(0,'/tmp/w/eng')
from engine import *
cf=sorted(glob.glob('/mnt/project-files/jobs/*statec-driver/gen/*/cmds.jsonl'))[-1]
def fix(x):
    return tuple(x) if x[0]!='b' else ('b',x[1],[[ (ts,[tuple(y) for y in xs]) for ts,xs in x[2][0]]])
c=step(([],[],2,'R'))
snaps=[]; t0=time.time()
prevL=None
for i,l in enumerate(open(cf)):
    x=json.loads(l)
    if x[0]=='b' or len(c[0])<=2 or len(c[1])<=2:
        snaps.append((i,x[0],c))
    c2=exec_cmd(fix(x),c)
    assert c2 is not None,i
    c=c2
    if i%50000==0: print(i,time.time()-t0,flush=True)
pickle.dump(snaps,open('/tmp/w/ana/snaps.pkl','wb'))
print('done',len(snaps))

# Run the driver from a start config, appending commands to OUT/cmds.jsonl and checkpointing the config.
import sys, json, os, time
from driver2 import *
import driver
which=sys.argv[1]; OUT=sys.argv[2]; batch=int(sys.argv[3]); maxbatches=int(sys.argv[4])
os.makedirs(OUT,exist_ok=True)
ck=os.path.join(OUT,'ckpt.json')
def enc(c): return [[[list(w),n] for w,n in c[0]],[[list(w),n] for w,n in c[1]],c[2],c[3]]
def dec(j): return ([(tuple(w),n) for w,n in j[0]],[(tuple(w),n) for w,n in j[1]],j[2],j[3])
if os.path.exists(ck):
    st=json.load(open(ck)); c=dec(st['cfg']); ncmd=st['ncmd']
    cf=os.path.join(OUT,'cmds.jsonl')
    if os.path.exists(cf):
        lines=open(cf).read().split('\n')
        lines=[l for l in lines if l]
        assert len(lines)>=ncmd
        if len(lines)>ncmd: open(cf,'w').write('\n'.join(lines[:ncmd])+'\n')
    for name,mac in st.get('new',{}).items():
        q1,d1,lin,rin,q2,d2,lout,rout=mac
        m=(q1,d1,tuple(lin),tuple(rin),q2,d2,[(tuple(w),n) for w,n in lout],[(tuple(w),n) for w,n in rout])
        driver.NEW[name]=m; MACROS[name]=m; MAC_ORDER.append(name)
else:
    c=CFGS[0] if which=='A' else step(([],[],2,'R')); ncmd=0
    json.dump({'cfg':enc(c),'ncmd':0,'new':{}},open(ck,'w'))
t0=time.time()
for it in range(maxbatches):
    res,cmds,c=drive2(c,batch)
    with open(os.path.join(OUT,'cmds.jsonl'),'a') as f:
        for x in cmds: f.write(json.dumps(x)+'\n')
    ncmd+=len(cmds)
    newm={k:[v[0],v[1],list(v[2]),list(v[3]),v[4],v[5],[[list(w),n] for w,n in v[6]],[[list(w),n] for w,n in v[7]]] for k,v in driver.NEW.items()}
    json.dump({'cfg':enc(c),'ncmd':ncmd,'new':newm,'res':res},open(ck+'.tmp','w')); os.replace(ck+'.tmp',ck)
    print(it,res,ncmd,'size %.3e'%size(c),'new',len(driver.NEW),'%.0fs'%(time.time()-t0),flush=True)
    if res!='MAXCMDS': break

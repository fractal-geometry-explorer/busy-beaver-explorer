# Exact driver run from the tape just after event 1 (synthetic: end-of-run tape jumped 1,728 sweeps by the
# countdown law, then simulated through the event). Records right-end snapshots for deriving the new rule.
import sys,os,pickle,gzip,time
import longrun
from driver2 import *
W=(1,0,1,1,1,1,1,1,1)
st=longrun.load(default=None)
if st is None:
    st={'c':pickle.load(open('start.pkl','rb')),'n':0,'rec':[],'seen':set()}
if '--verify' in sys.argv:
    c=st['c']; assert c[2] in range(6) and st['n']>=0; print('verify ok',st['n']); sys.exit(0)
c=st['c']; last=time.time()
while True:
    res,cmds,c=drive2(c,20); st['n']+=len(cmds)
    if res!='MAXCMDS':
        st['c']=c; st['result']=res; longrun.save(st,progress='%s at %d'%(res,st['n'])); print(res); sys.exit(0)
    if len(c[0])<=3:
        bl=[n for w,n in c[1] if w==W and n>=50]
        key=(bl[-1] if bl else 0, len(c[0]), c[2], c[3], tuple(w for w,n in c[1][-12:]))
        if key not in st['seen']:
            st['seen'].add(key); st['rec'].append((st['n'],c[0],c[1][-80:],c[2],c[3],len(c[1])))
    if time.time()-last>240:
        st['c']=c
        bl=[n for w,n in c[1] if w==W and n>=50]
        longrun.save(st,progress='n=%d recs=%d R1=%s runs=%d'%(st['n'],len(st['rec']),bl[-1] if bl else '-',len(c[0])+len(c[1])))
        last=time.time()

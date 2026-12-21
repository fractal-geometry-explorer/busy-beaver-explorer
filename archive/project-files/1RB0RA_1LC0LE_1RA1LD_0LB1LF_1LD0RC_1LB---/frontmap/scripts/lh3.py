import sys,time,json
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0RA_1LC0LE_1RA1LD_0LB1LF_1LD0RC_1LB---/py')
import frontmap as F
from lstep3 import lstep3,same,isQ
from bbtools.cycles import Accelerator
sys.set_int_max_str_digits(0)
N=int(sys.argv[1]); check=sys.argv[2]=='check'; log=open(sys.argv[3],'w')
def regular(ls): return ls[3][0][1]>=0
ls,tm=F.level_state(F.START),F.START; acc=None; C={}; t0=time.time()
for n in range(1,N+1):
    pred=lstep3(ls) if ls is not None and ls[2]>=400 else None
    near=ls is not None and ls[3][0][1]<=3
    if pred is not None and regular(pred) and regular(ls) and not (check and near):
        ls,tm=pred,None; C['map']=C.get('map',0)+1; continue
    if tm is None: tm=F.state_of(ls)
    if acc is None: acc=Accelerator(F.build(tm))
    res=F.tm_next(tm,acc)
    if res[0]=='HALT': print('HALT',n); log.write(json.dumps({'n':n,'HALT':1})+'\n'); break
    tm=res[0]; got=F.level_state(tm)
    if pred is not None:
        ok=same(pred,got) if got is not None else (pred[2]==tm[2] and (tm[1]==0 or pred[:2]==('N',tm[1])))
        if not ok:
            C['bad']=C.get('bad',0)+1
            log.write(json.dumps({'n':n,'bad':1,'pre':[ls[0],ls[1],ls[2]%729,ls[3],ls[4]],'pred':[pred[0],pred[1],pred[3]],'got':got and [got[0],got[1],got[3],got[4]]})+'\n'); log.flush()
        C['checked']=C.get('checked',0)+1
    else:
        C['tm']=C.get('tm',0)+1
        log.write(json.dumps({'n':n,'tm':1,'pre':ls and [ls[0],ls[1],ls[2]%729,ls[3],ls[4]],'got':got and [got[0],got[1],got[3],got[4]]})+'\n'); log.flush()
    ls=got if got is not None else pred
    if n%100000==0: print(n,C,F.digits(ls[2]) if ls else None,round(time.time()-t0),flush=True)
print('done',C,round(time.time()-t0))

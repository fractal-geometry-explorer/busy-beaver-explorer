"""longrun wrapper for the exact accelerated simulator of
1RB1LE_1RC1LD_1RD0LF_0LA0RD_---1LB_0LD1LF (G12 family 3, machine T).
State = epoch start (n, tape, t) + engine offset; results = the event log."""
import os, sys, time, json
import longrun, jumper
TMAX=float(os.environ.get('TMAX','1e300'))
S0=json.load(open('start.json')); t0,n0,R0=S0['t'],S0['n'],S0['rest']
st=longrun.load(default=dict(n=n0,s='0'+'1'*n0+R0,t=t0,boff=0,lastmid=None,log=[],nep=0))
last=[time.time()]
def log(x): st['log'].append(x); print(x[:200],flush=True)
def on_epoch(n,s,t):
    st.update(n=n,s=s,t=t,boff=getattr(jumper.run,'boff',0),lastmid=getattr(jumper.run,'lastmid',None)); st['nep']+=1
    if time.time()-last[0]>120:
        open('events.log.tmp','w').write('\n'.join(st['log'])+'\n'); os.replace('events.log.tmp',os.path.join(os.environ.get('LR_CKPT','.'),'events.log'))
        longrun.save(st,progress=f"epochs={st['nep']} n={n} t={t:.4e}"); last[0]=time.time()
jumper.run.on_epoch=on_epoch
jumper.run.boff=st['boff']; jumper.run.lastmid=st['lastmid']
if st['log'] and st['log'][-1].startswith(f"EPOCH {st['t']} "): st['log'].pop()
jumper.run((st['n'],st['s']),st['t'],TMAX,log)
longrun.save(st,progress=f"DONE epochs={st['nep']} t={st['t']:.4e}")
open(os.path.join(os.environ.get('LR_CKPT','.'),'events.log'),'w').write('\n'.join(st['log'])+'\n')

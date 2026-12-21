# usage: fwd2.py MACHINE in.json add N out_prefix  -- stream left-end events of run_list, save list every 25 events
import sys, json, time; sys.path.insert(0,'.')
import fast, frames, hybrid
m, inp, add, n, pre = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
d=json.load(open(inp)); base=d['event']
fr,fa,st=frames.info(m)
l=[d['list'][0]+add]+d['list'][1:]
log=open(pre+'.log','a'); t=time.time()
h = fast.Fast(fa)
sim = hybrid.FastRLE(fa); sim.right = hybrid.runs_of(((0,), tuple(l))); sim.q = 0; h.top=[]; h.sim=sim
cnt=[0]
class Stop(Exception): pass
def ev(s, L):
    if all(all(c == 0 for c in w) for w, k in s.left):
        cnt[0]+=1; i=base+cnt[0]-1
        log.write("%d %d %s\n"%(i, len(str(s.steps)), json.dumps(L[:5]))); log.flush()
        if cnt[0]%25==0:
            json.dump({'event':i,'list':[L[0]-add]+list(L[1:]),'rel_steps':str(s.steps)}, open(pre+'.json','w'))
        if cnt[0]>n: raise Stop
try:
    h._run(sim, 0, stop_left=False, N=10**5000, on_event=ev)
except Stop: pass
log.write("END %.0fs F %d\n"%(time.time()-t, len(h.fev))); log.close()

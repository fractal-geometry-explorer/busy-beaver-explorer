import sys, os
sys.path.insert(0, os.getcwd())
import frontmap as F
def trace(st, maxv=400):
    r=F.build(st); out=[]
    while True:
        if not r.step(): print('HALT'); return
        if r.dir==-1 and len(r.left)==1 and r.state==3:
            t=F.text(F.words(r.runs()[1]))
            out.append((r.steps,t))
            ps=F.phase_start(r)
            if ps is not None and r.steps>10: break
            if len(out)>maxv: break
    return out
st=eval(sys.argv[1])
for s,t in trace(st): print(s, t[:200])

import sys,subprocess,os
from symsim import *
M=sys.argv[1]; mode=sys.argv[2]
def flat(s):
    out=''
    for g in s.segs:
        if g[0]=='L': out+=g[1]
        elif g[2] is not INF: out+=g[1]*lin(g[2]).k
    return out.strip('0')
for N in [int(float(x)) for x in sys.argv[3:]]:
    s=blank_sim(M); s.use_loops=(mode=='loops')
    try: r=s.run(maxsteps=N)
    except Halt: r='HALT'
    tot=None if s.jsteps is None else s.steps+lin(s.jsteps).k
    ok=''
    if tot is not None and tot<3e10:
        d=subprocess.run([os.path.join(os.path.dirname(os.path.abspath(__file__)),'tapeat'),M,str(tot)],capture_output=True,text=True).stdout.split()
        ok=(d[0]==flat(s))
    print(N,r,tot,ok,len(s.rules),'rules;',s.show(40)[:300])
    for l in s.log[:8]: print('    ',l)

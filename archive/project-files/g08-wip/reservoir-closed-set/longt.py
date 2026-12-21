import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/py')
import epochs
from fam import name
t=sys.argv[1]; out=[]
for n in range(100,124):
    r=epochs.next_epoch(n,t,steps=10**11)
    out.append(name(r[2]) if len(r)>1 else r[0])
print(t, " ".join(out), flush=True)

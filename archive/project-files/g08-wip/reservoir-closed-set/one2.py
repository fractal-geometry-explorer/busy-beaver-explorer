import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/py')
import epochs
a=sys.argv[1].split()
t=a[0] if len(a)==2 else ""; n=int(a[-1])
r=epochs.next_epoch(n, t, steps=3*10**11)
print(t or "EMPTY",n,*r,flush=True)

import sys
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB0LA_1RC0RE_0LD0RF_1LA1LD_0RA1RE_---0LC/py')
import epochs
t=sys.argv[1]; n=int(sys.argv[2])
r=epochs.next_epoch(n, epochs.TAILS.get(t,t), steps=3*10**11)
print(t,n,*r,flush=True)

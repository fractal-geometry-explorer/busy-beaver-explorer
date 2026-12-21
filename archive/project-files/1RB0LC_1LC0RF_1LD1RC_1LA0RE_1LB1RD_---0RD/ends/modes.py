import sys
sys.path.insert(0,'.')
from obs import TM,T
N=1<<21
t=bytearray(N); h=N//2; lo=hi=h; st=0
def stepn():
    global h,st,lo,hi
    r=T[(st,t[h])]
    t[h]=r[0]; h+=r[1]; st=r[2]; lo=min(lo,h); hi=max(hi,h)
for i in range(int(sys.argv[1])): stepn()
for trip in range(int(sys.argv[2])):
    while not (h<=lo+6): stepn()
    # at left end; record dense tape block starts
    t0=bytes(t)
    while h<hi-2: stepn()
    starts=[x for x in range(lo+40,hi-40) if t0[x]==1 and t0[x-1]==0]
    # label by rightward state: recompute: we don't have states; use alternating parity from left among starts
    mn=h; arr={}
    while h>lo+40:
        if h<mn: mn=h; arr[h]=st
        stepn()
    seq=[]
    for k,x in enumerate(starts):
        s=arr.get(x-1)
        if s is None: continue
        seq.append('ABCDEF'[s])
    # mode per boundary: pattern alternates; compress into runs of (state at even-indexed boundaries)
    ev=''.join(seq[0::2]); od=''.join(seq[1::2])
    print(trip, 'even', ev[:50], 'odd', od[:50])

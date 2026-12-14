"""For a whole phase (t1 = phase start, t2 = next phase start): per letter position of W(t1): size j, phase x,
normal B-calls received n, the crossing pattern after them, and the final content at t2."""
import sys
from xseq import run
t1,t2=int(sys.argv[1]),int(sys.argv[2])
W,L,rest,bounds,res,W2,w0=run(t1,t2)
for k,(kk,f,tr) in enumerate(res):
    c1=W2[bounds[k]-w0:bounds[k+1]-w0] if k<len(L) else W2[bounds[k]-w0:]
    if k<len(L):
        j,x=L[k]; m=1<<(j-1)
        print('P',j,x,f,f%(2*m) if True else '', c1, '|', tr)
    else: print('END', W[bounds[k]-w0:], '->', c1, '|', tr)
print('W2', W2)

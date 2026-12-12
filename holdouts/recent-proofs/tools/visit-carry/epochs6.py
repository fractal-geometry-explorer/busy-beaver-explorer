"""Snapshots of both sides (letters after flushing pending visits) at every overflow, for the epoch map."""
import sys, time, math
from lazy6 import Batched6
sp=lambda x: None if x=='-' else (x.split(',')[0],x.split(',')[1],int(x.split(',')[2]))
tm,a,b,N=sys.argv[1],sp(sys.argv[2]),sp(sys.argv[3]),int(sys.argv[4])
z=Batched6(tm,a,b); last=(0,0); k=0
def w(S):
    return ''.join(map(str,S.C))+' | '+' '.join(''.join(map(str,c))+('^%d'%p if p and p<100 else ('^2^%.1f'%math.log2(p) if p else '')) for c,p in S.tail)
while k<N:
    if z.run_batched(50): print('HALT'); break
    o=(z.Ls.overflows,z.Rs.overflows)
    if o!=last:
        last=o; k+=1
        print(o,'ABCDEF'[z.q],z.h,'log10',round(math.log10(max(1,z.steps+z.Ls.raw+z.Rs.raw)),1))
        print('   L',w(z.Ls)[:300]); print('   R',w(z.Rs)[:300],flush=True)

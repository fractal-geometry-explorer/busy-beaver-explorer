"""Gaps between the run-out moments of neighbouring digits along the lazy-timer run (accel3.py).

For neighbouring digits j (higher) and j+1 of the lazy part U, with run-out sweeps T_j and T_(j+1),
g = |T_j - T_(j+1)| / 4^b, b the index from the bottom of the lower digit (4^b sweeps is its period); with the
run-out keys key_j / 4^(j+1) of accel3.py (in overflows) this is g = |4 key_j - key_(j+1)| / 4.  Each pair is
measured once, when the lower digit enters U.  Prints the smallest gaps and, per 100 decades of steps, how many
pairs have g of each order of magnitude below 10^4.

usage: python3 gaps.py D      run to 10^D steps (gaps.py 3000: 247,616 pairs, 30 s)
"""
import collections
import math
import os
import sys
import time

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import accel3  # noqa: E402
def num_of(A,N): return 4*(A-2)+3 if N>=2 else 4*(A-1)+1
class G(accel3.Run3):
    def __init__(s):
        s.gmin=None; s.seen=set(); s.hist=collections.Counter(); s.npairs=0; s.worst=[]
        super().__init__()
    def rec(s, j):
        U=s.U
        a=num_of(U[j][0],U[j][2]); b=num_of(U[j+1][0],U[j+1][2])
        key=(U[j][1],U[j+1][1])
        if key in s.seen: return
        s.seen.add(key)
        gi=abs(4*a-b)
        g=gi/4 if gi.bit_length()<1000 else float('inf')
        s.npairs+=1
        dec=len(str(s.S))//100*100
        s.hist[(dec, (int(math.floor(math.log10(g))) if g<1e300 else 300) if g>0 else -99)]+=1
        s.worst.append((g, j, len(U), len(str(s.S))))
        s.worst.sort(); s.worst=s.worst[:12]
    def push_low(s, sep, n):
        super().push_low(sep, n)
        if len(s.U)>=2: s.rec(len(s.U)-2)
lim=int(sys.argv[1]); r=G(); t0=time.time()
while len(str(r.S))<lim:
    r.step()
print('pairs measured',r.npairs, 'time',time.time()-t0)
for w in r.worst: print('g=%.4g  pair (top index %d,%d) of %d digits, at ~10^%d steps'%(w[0],w[1],w[1]+1,w[2],w[3]))
decs=sorted(set(d for d,_ in r.hist))
for d in decs:
    row={e:c for (dd,e),c in r.hist.items() if dd==d}
    print('10^%d..: '%d + ' '.join('1e%d:%d'%(e,row[e]) for e in sorted(row) if e<4))

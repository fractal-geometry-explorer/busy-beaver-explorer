"""Compare the pair-level sweep (sweep.py) with the true run, visit by visit.

usage: python3 verify_sweep.py VSIM V0 N     (VSIM: c/vsim.c compiled; the run is exact to visit 9310, then the block
is cut to 10 words, which does not change R)
"""
# compare the pair-level sweep model (sweep.py) with the true run (vsim, block cut to 10 words) visit by visit
import sys
import os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from sweep import sweep
import truebits
truebits.VSIM=sys.argv[1]
V0=int(sys.argv[2]); N=int(sys.argv[3])
rs=truebits.get(V0,N)
L0=min(len(s) for v,s in rs)
def bits_of(s): return [int(s[i]) for i in range(L0-2,-1,-2)]
R=bits_of(rs[0][1]); bad=0
for i in range(len(rs)-1):
  k=(len(rs[i][1])-L0)//2
  r=sweep(R,k,n=2)
  assert r[0]=='OK',r[0]
  R=r[1]
  if R!=bits_of(rs[i+1][1]): bad+=1; print('mismatch at',rs[i+1][0]); break
print('compared',len(rs)-1,'sweeps from visit',rs[0][0],'mismatches',bad)

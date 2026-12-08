"""Print every visit (tick) of phases whose start time is in [lo,hi]: t L |W| runlengths(W). usage: ticks.py MACHINE LOG10 lo hi"""
import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
m=sys.argv[1]; lim=10**int(sys.argv[2]); lo=float(sys.argv[3]); hi=float(sys.argv[4])
h=Hybrid(m)
def rl(W):
    s=''.join(map(str,W)); return '.'.join(str(len(x)) for x in s.split('0'))
for t,L,W in h.visits(lim):
    if t=="HALT": print("HALT"); break
    if t>hi: break
    if t>=lo: print(sci(t),L,len(W),rl(W)[:int(sys.argv[5]) if len(sys.argv)>5 else 400],flush=True)

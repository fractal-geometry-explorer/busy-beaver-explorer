"""Dump the word at each phase start and at the last visit of each phase. usage: phases.py MACHINE LOG10"""
import os,sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py'))
from clock import Hybrid, sci
m=sys.argv[1]; lim=10**int(sys.argv[2])
h=Hybrid(m); g=h.c.g
prev=None
def s(W): return ''.join(map(str,W))
for t,L,W in h.visits(lim):
    if t=="HALT": print("HALT"); break
    if prev is None or L!=prev[1]+g:
        if prev: print("END  ",sci(prev[0]),prev[1],len(prev[2]),s(prev[2]),flush=True)
        print("START",sci(t),L,len(W),s(W),flush=True)
    prev=(t,L,W)

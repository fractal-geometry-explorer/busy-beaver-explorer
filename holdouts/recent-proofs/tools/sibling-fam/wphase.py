"""Phase table of a clock-and-word machine: at every visit of the clock end, the block L and the word W; one line per
phase (a visit whose L is not the previous L + g).  usage: python3 wphase.py MACHINE LOG10STEPS"""
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../')+'1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE/py')
from clock import Hybrid, sci
m=sys.argv[1]; lim=10**int(sys.argv[2])
h=Hybrid(m); g=h.c.g
ph=None; last=None
def out(p): print(f"start {sci(p[0])} L0={p[1]} |W|0={p[2]} ones0={p[3]} Lmax={p[4]} |W| {p[5]}..{p[6]} ticks={p[7]}",flush=True)
for t,L,W in h.visits(lim):
    if t=="HALT": print("HALT"); break
    if last is None or L!=last+g:
        if ph: out(ph)
        ph=[t,L,len(W),sum(W),L,len(W),len(W),0]
    ph[4]=max(ph[4],L); ph[5]=min(ph[5],len(W)); ph[6]=max(ph[6],len(W)); ph[7]+=1
    last=L
out(ph)

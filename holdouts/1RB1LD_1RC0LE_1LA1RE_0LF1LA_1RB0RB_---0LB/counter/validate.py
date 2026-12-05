"""Check the engine against direct simulation: from the tape at turn 1000, advance to turns 2000, 4000 and 8000
and compare tape, step count and block length with dumps.txt (written by dump.c).

usage: python3 validate.py
"""
import os, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from engine import *
lines=open(os.path.join(HERE,'dumps.txt')).read().split('\n')
t0,s0,N0,bl0=load_dump(lines[0])
for ln in lines[1:]:
    if not ln.strip(): continue
    t1,s1,N1,bl1=load_dump(ln)
    sid=from_blocks(bl0); k=len(bl0)
    nsid,ph,st,done=run_budget(k,sid,N0%6,t1-t0)
    assert st[0]==t1-t0,(st[0],done)
    six=st[1]*N0+st[2]; assert six%6==0
    steps=s0+six//6; N=N0+3*st[0]
    ok = to_blocks(nsid)==bl1 and steps==s1 and N==N1
    print(t1, ok, steps, s1, N, N1, COUNT, len(MEMO))

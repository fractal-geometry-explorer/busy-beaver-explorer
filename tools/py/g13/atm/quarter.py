"""A quarter round: the bottom run of a round opens and its sub-round ends in a split on it.  Then the next round
starts on a first block of (b + 1) // 4, b the first block of the round.  Tested here on random rounds of two to
four blocks, for both machines; prints machine, quarter rounds, exceptions (0), other rounds whose first block falls
below a third.  usage: python3 tools/py/g13/atm/quarter.py"""
import os
import sys,random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atm import *
random.seed(2)
for m,P in MACHINES.items():
    n=0;bad=0;other=0
    for _ in range(40000):
        k=random.choice([2,2,3,4]); B=[random.randrange(2000,9000) for _ in range(k)]
        S=[];frame=False;b0=B[0];split=False;B=list(B)
        try:
            while True:
                kind,frame,_=step(S,frame,B,P)
                if kind=='split' and len(S)==1: split=True
                if not S and not frame: break
        except Degenerate: continue
        if split:
            n+=1
            exp=(b0+1)//4
            if B[0]!=exp: bad+=1
        elif B[0]*3<b0: other+=1
    print(m,n,bad,other)

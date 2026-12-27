"""Chains of quarter rounds from two-block round starts.  A quarter round (the bottom run opens and its sub-round ends
in a split on it) takes the first block b to (b + 1) // 4.  For every round start [b, c] with b odd and lo <= b, c < hi
this follows the rounds while they are quarter rounds and prints how many starts give each chain length, the
longest chains, and the starts whose chain leaves the rules of the arithmetic machine.

usage: python3 tools/py/g13/atm/chains.py <0|1> <lo> <hi>      0, 1: the machine, in the order of atm.MACHINES"""
import collections
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from atm import *
def chain(B,P,maxr=40):
    """follow rounds from round start B while each is a quarter round; returns (length, list of round starts, why stopped)"""
    S=[];frame=False;B=list(B);hist=[list(B)];n=0
    while n<maxr:
        pb=B[0];split=False
        try:
            while True:
                kind,frame,_=step(S,frame,B,P)
                if kind=='split' and len(S)==1: split=True
                if not S and not frame: break
        except Degenerate as e:
            return n,hist,'exit: '+str(e)
        if not split: return n,hist,'ends'
        n+=1; hist.append(list(B))
    return n,hist,'max'
if __name__=="__main__":
    mi=int(sys.argv[1]); P=list(MACHINES.values())[mi]; lo,hi=int(sys.argv[2]),int(sys.argv[3])
    best=collections.Counter(); ex={}; exits=[]
    for b in range(lo|1,hi,2):
        for c in range(lo,hi):
            n,h,why=chain([b,c],P)
            best[n]+=1
            if n not in ex: ex[n]=(h,why)
            if why.startswith('exit'): exits.append((n,b,c,why,h[-1]))
    print(sorted(best.items()))
    for n in sorted(ex)[-3:]: print(n,ex[n])
    print(len(exits),'exits');
    for e in exits[:15]: print(e)

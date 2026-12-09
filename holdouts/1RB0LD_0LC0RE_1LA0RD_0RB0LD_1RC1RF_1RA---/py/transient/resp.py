# Region response table: for a region word (nearest head first), entry state s, and a left oracle (sequence of
# return states for successive calls), run until exit right; report calls made, exit state and region after.
import os, sys, itertools
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..'))
from chain import seg, SimError, W
def run(word, s, answers, maxcalls=6):
    lk=[]; rk=list(word); calls=[]; k=0
    # seg uses lk = cells to the left of head (nearest first), rk = cells from head rightwards; region is to the LEFT
    # of the head entering it: head enters region's nearest cell moving left: set lk=word, rk=[] and state s...
    lk=list(word); rk=[]
    # entering: head is on the region's nearest cell
    rk=[lk[0]]; lk=lk[1:]
    ai=0
    while True:
        try: r=seg(lk,rk,s)
        except SimError: return ('HALT',calls)
        kind,steps,ns,lk2,rk2=r
        k+=steps
        if kind=='ret':
            return (ns, calls, lk2[::-1], k)
        if kind=='call':
            if ai>=len(answers) or len(calls)>=maxcalls: return ('?',calls+[ns],None,k)
            calls.append(ns+'>'+answers[ai]); a=answers[ai]; ai+=1
            # head comes back out of the left region onto the first cell of rk2, in state a
            lk=[]; rk=rk2; s=a
            # after return the head is on rk2[0]; lk empty

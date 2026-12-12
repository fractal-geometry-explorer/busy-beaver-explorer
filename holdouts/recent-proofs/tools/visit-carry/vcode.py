"""Find variable-width letter codes: for a side (inward direction) and states F,B, collect words w (len<=L) with visit rules
V(w X) = w' V^k(X) whose orbit stays among rule words; keep minimal ones (no proper prefix is a rule word).
Then measure how much of a concrete tape region they parse."""
import itertools, sys, json
from lazy3 import visit_calls, Lazy3
from visit_screen import parse
def code(T,F,B,inw,L=7):
    rules={}
    for n in range(1,L+1):
        for w in itertools.product((0,1),repeat=n):
            if any(w[:m] in rules for m in range(1,n)): continue   # minimal only
            r=visit_calls(T,w,F,B,inw,limit=4000)
            if r: rules[w]=r
    return rules
def parse_cov(rules, cells):
    """greedy prefix parse from index 0; returns cells parsed"""
    i=0; n=len(cells)
    while i<n:
        for m in range(1,8):
            if tuple(cells[i:i+m]) in rules: i+=m; break
        else: break
    return i
if __name__=='__main__':
    M=[("1RB0RE_1LC1RA_1LD0LC_0RE0LA_1RA1RF_0RA---",("C","A",4),("A","C",4)),
   ("1RB0RE_1LC1RA_1LD0LC_1LA0LA_1RA0RF_0RA---",("C","A",4),("A","C",4)),
   ("1RB0RA_1RC0RC_1LD0LE_1RA1LC_1LC0LF_0LC---",("C","A",4),("A","C",4)),
   ("1RB0RA_0LC0RE_1LE1LD_0LE---_1LF0LC_1RA1LE",("E","A",4),("A","E",4)),
   ("1RB0RB_1LC0LE_1RD1LB_1RA0RD_1LB0LF_0LB---",("B","D",4),("D","B",4)),
   ("1RB0RF_1RC0RA_1LD1RB_1LE0LD_1LB0LB_0RB---",("D","B",4),("B","D",4)),
   ("1RB1RF_1RC0RA_1LD1RB_1LE0LD_0RA0LB_0RB---",("D","B",4),("B","D",4)),
   ("1RB0LD_1LC1RE_1LF0RA_1LA1LD_1RC0RE_---1LC",("D","E",4),("E","D",4))]
    for tm,ls,rs in M:
        z=Lazy3(tm,ls,rs); z.run(3_000_000); T=z.T
        for side,S,inw in (('L',z.Ls,-1),('R',z.Rs,1)):
            cells=list(S.C)
            if len(cells)<30: continue
            best=None
            for F,B in itertools.product(range(6),range(6)):
                rules=code(T,F,B,inw)
                if not rules: continue
                for off in range(6):
                    c=parse_cov(rules,cells[off:])
                    if best is None or c>best[0]: best=(c,off,'ABCDEF'[F],'ABCDEF'[B],sorted(''.join(map(str,w)) for w in rules)[:14])
            print(tm,side,len(cells),'best',best[:4],best[4],flush=True)

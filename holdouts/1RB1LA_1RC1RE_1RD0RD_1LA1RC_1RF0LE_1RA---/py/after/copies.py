"""Compare lean/GapCopies.lean with the real run after its collapse, by jumps: two gaps with k copies of a word on their left.

usage: python3 copies.py [seconds]     (about 10 minutes)

First gap: how many copies are left when the next string is reached.  Second gap: the number of copies and the block behind them.
There the run by jumps stops being quick, because every copy sends a packet of its own; copies_small.py checks that rule cell by cell.
"""
import sys,os,re
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from after import *
from collapse import words
END='a^2 u 1^4 u 1^4 a^2 u 1^10 a^2 u 1^4 a 1^12 a^3 u 1^4 u 1^4 u 1^4 a^2 u 1^6'       # what a way over K leaves (as in gap_rule.py)
Q1='a 1^6 a 1^8 a^2 u 1^6 a^2 u 1^6'                                                  # the two strings begin like this
Q2='a 1^6 a u a 1^8 u^2 a 1^6 a u a 1^8 u^2'
r,B=collapse_start(HERE+'/452211.txt'); ck0=r.ck; st={'z':0,'one':None}
def pieces():
    try: return segs([(w,k) for w,k in r.s.L])
    except Overlap: return None
def copies(S,Q,per):
    """the piece that begins like Q and its number of copies, beyond those written out"""
    return [int(E[0]) for (q,m),E in S if m and m[0][1]==per and words(q).startswith(Q)]
def ck(z):
    if z!=st['z']-4 and z>10**31 or st['one'] and z>st['z']:
        x=pieces()
        if x:
            S,Bl=x; (q,m),E=S[-1]; t=words(q); c=[int(v) for v in E]
            if st['one']:
                k,t0=st['one']; st['one']=None; p=r.trips-t0; j=(p-112349)//(5*4**7); left=copies(S,Q1,16)
                print(f'first gap: {p} packets, {j} turns; copies {k-10-2*j} by the rule, {left} in the run',flush=True)
            elif t.endswith(END) and len(c)==1 and m[0][1]==16 and t.startswith(Q1): st['one']=(c[0],r.trips); print('first gap:',c[0],'copies, new gap',z,flush=True)
            elif t.endswith(END) and len(c)==1 and m[0][1]==38 and t.startswith(Q2): print('second gap:',c[0],'copies, block',int(Bl[-1]),'new gap',z,flush=True); os._exit(0)
    st['z']=z; ck0(z)
r.ck=ck
print(way_back(r,B,float(sys.argv[1]) if len(sys.argv)>1 else 3000,0))

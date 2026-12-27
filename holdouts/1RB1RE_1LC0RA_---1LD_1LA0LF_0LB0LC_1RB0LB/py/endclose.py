"""A closed set of states (ending, last M pieces) for 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB (27 December 2026).

Starts from the states seen at the 11,464 arrivals of the run (arrivals.txt of c/arrivals.c), groups large pieces
(a >= AC kept as AC + (a - AC) mod 4, k >= KC as KC + (k - KC) mod 2), and searches the successors under one round
(c/endclose.c, V random fillers of F pieces in front) until no new state comes.  Prints the size of the closed set, the
endings in it, the halts, and the smallest endings in state E with a = 3 mod 4.

  gcc -O2 -o /tmp/endclose c/endclose.c
  python3 py/endclose.py M V LEVELS AC KC [F] < /tmp/arrivals.txt      e.g. 2 60 100 16 9
Trust: tests, not a proof: the fillers are a sample, and grouping large pieces is not shown to be exact.
"""
import subprocess, sys, collections, os
M=int(sys.argv[1]); V=int(sys.argv[2]); levels=int(sys.argv[3]); AC=int(sys.argv[4]); KC=int(sys.argv[5]); F=int(sys.argv[6]) if len(sys.argv)>6 else 12
def ca(a): return a if a<AC else AC+(a-AC)%4
def ck(k): return k if k<KC else KC+(k-KC)%2
def canon(s):
    f=s.split(); ps=list(map(int,f[3:]))
    return ' '.join(f[:3]+[str(ca(ps[i]) if i%2==0 else ck(ps[i])) for i in range(len(ps))])
S0=set()
for l in sys.stdin:
    f=l.split()
    if not f or f[0] not in 'BE': continue
    ps=f[3:35]
    S0.add(canon(' '.join([f[0],f[1],f[2]]+ps[len(ps)-2*M:])))
E0={tuple(s.split()[:3]) for s in S0}
seen=set(S0); frontier=list(S0); special=collections.Counter(); lev=0
for lev in range(levels):
    out=subprocess.run([os.environ.get('ENDCLOSE', '/tmp/endclose'),str(M),str(V),str(F)],input='\n'.join(frontier)+'\n',capture_output=True,text=True).stdout
    new=set()
    for line in out.splitlines():
        a,b=line.split(' -> ')
        if b in ('HALT','ODD','UNDECIDED'): special[b]+=1; continue
        b=canon(b); e=tuple(b.split()[:3])
        if e not in E0: special[e]+=1
        if b not in seen: seen.add(b); new.add(b)
    frontier=list(new)
    if not frontier: break
ends={tuple(s.split()[:3]) for s in seen}
e3=sorted((e for e in ends if e[0]=='E' and int(e[1])%4==3), key=lambda e:(int(e[1]),int(e[2])))
def reach(st):
    f = st.split(); ps = list(map(int, f[3:])); pcs = [(ps[i], ps[i + 1]) for i in range(0, len(ps), 2)]
    for a, k in reversed(pcs):
        if k == 1 and a not in (2, 4): return True
        if not (a % 4 == 2 or (a, k) == (4, 1)): return False
    return False
dangerous = sorted(st for st in seen if st.split()[0] == 'E' and int(st.split()[1]) % 4 == 3 and reach(st))
danger = len(dangerous)
for st in dangerous: print('in reach:', st)
print(f'M={M} V={V} AC={AC} KC={KC}: observed {len(S0)}, closed after {lev+1} levels: {len(seen)} states (closed={not frontier}); endings {len(ends)} ({len(ends-E0)} new); halts/odd {dict((k,v) for k,v in special.items() if isinstance(k,str))}; smallest E endings a=3 mod 4: {e3[:3]}; states in E with a = 3 mod 4 and a piece (a, 1), a not 2 or 4, in plain reach: {danger}')

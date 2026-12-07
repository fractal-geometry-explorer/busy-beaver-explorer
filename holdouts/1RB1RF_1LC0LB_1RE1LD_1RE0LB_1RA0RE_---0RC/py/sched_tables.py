"""The tables of lean/Sched.lean for 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC (7 December 2026): for w = 13 + r, r < 54,
the A-orbit at the flip of width w and the E-orbit after it (indices into orbitsA / orbitsE of lean/Bounce.lean), and
the four send counts of each epoch, cross-checked against py/epochproof.py.

  python3 py/sched_tables.py        # prints tabA, tabE and checks the counts for w = 13..60
"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sys; sys.path.insert(0,'.')
import window_lean as wl
from epochs import GF,I0,T0
ts,Gs,passes,graph=wl.collect()
nodes=list(graph); idx={n:i for i,n in enumerate(nodes)}
succ=[idx[(graph[n][0],n[1])] for n in nodes]; sends=[graph[n][1] for n in nodes]
def orbit(i):
    seen=[]
    while i not in seen: seen.append(i); i=succ[i]
    p=seen.index(i); return seen[:p],seen[p:]
OA=[orbit(idx[(tuple(int(c) for c in GF+t+I0),'A')]) for t in ts]
OE=[orbit(idx[(tuple(int(c) for c in g+T0+I0),'E')]) for g in Gs]
def at(o,k):
    pre,cy=o
    return pre[k] if k<len(pre) else cy[(k-len(pre))%len(cy)]
def W(i): return nodes[i][0]
startA={W(o[0][0] if o[0] else o[1][0]):j for j,o in enumerate(OA)}
startE={W(o[0][0] if o[0] else o[1][0]):j for j,o in enumerate(OE)}
def cnt(o,s,N):
    pre,cy=o; p=len(pre); c=len(cy)
    f=lambda i: sends[i].count(s)
    if N<=p: return sum(f(at(o,k)) for k in range(N))
    q,r=divmod(N-p,c)
    return sum(map(f,pre))+q*sum(map(f,cy))+sum(f(cy[j]) for j in range(r))
a=25; tabA=[];tabE=[]; rows=[]
for w in range(13,13+56):
    N=3*2**w
    oa=OA[a]; e=startE[W(at(oa,N))]; oe=OE[e]
    tabA.append(a); tabE.append(e)
    rows.append((w,cnt(oa,'A',N),cnt(oa,'E',N),cnt(oe,'E',N),cnt(oe,'A',N)))
    a=startA[W(at(oe,N))]
print(tabA[:54]==tabA[54:]+tabA[2:54] or (tabA[54],tabA[0],tabA[55],tabA[1]))
print('tabA',tabA[:54]); print('tabE',tabE[:54])
for r in rows[:8]: print(r)

import epochproof as ep
from epochs import G13
G=G13; bad=0; w=13
# flip of width 13 t from base
t='0111000100010011'
for w in range(13,61):
    N=3*2**w
    a0,E,fin=ep.mode_run(tuple(int(c) for c in GF+t+I0),'A',N)
    G=''.join(map(str,fin[:28]))
    a,e,fin2=ep.mode_run(tuple(int(c) for c in G+T0+I0),'E',N)
    t=''.join(map(str,fin2[28:44]))
    oa=OA[tabA[(w-13)%54]]; oe=OE[tabE[(w-13)%54]]
    mine=(cnt(oa,'A',N),cnt(oa,'E',N),cnt(oe,'E',N),cnt(oe,'A',N))
    if mine!=(a0,E,e,a): bad+=1; print('MISMATCH',w,mine,(a0,E,e,a))
print('crosscheck 13..60 mismatches',bad)
print(sorted(set(r[1] for r in rows)))

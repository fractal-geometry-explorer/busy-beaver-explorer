"""Exact left-part transitions: for each chain state S (far-first) and each passing group g that can sit next to it,
apply the proved pass core to [g]+reversed(S) and report the new far groups. Alphabet: groups adjacent to the left
part when a carry reaches it, collected from macro runs (ALPHA) and closed under the core rules."""
import sys, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA/py')
import group_macro as G
from group_pass import fmt
P=lambda s:[tuple(map(int,x.split('.'))) for x in s.split()]
CHAIN=['1.2','1.3 4.1','1.3 5.1 5.1','1.3 5.1 6.2','1.3 6.8 2.3','1.3 5.2 2.1','1.3 5.2 3.5','1.4 2.6 2.1','1.4 2.5 2.3']
alpha=[(p,q) for p in range(1,10) for q in range(2,14) if G.isPass((p,q))]
for s in CHAIN:
    S=P(s); out=collections.defaultdict(list)
    for g in alpha:
        r=G.core([g]+list(reversed(S)))
        if r[0]=='ok': res=fmt(list(reversed(r[1]))[:len(S)+1])
        else: res=r[0]
        out[res].append('%d.%d'%g)
    print(s, '=>')
    for k,v in sorted(out.items(), key=lambda z:-len(z[1])): print('    ',k,':',' '.join(v[:30]), '...' if len(v)>30 else '')

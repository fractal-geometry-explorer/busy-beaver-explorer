"""Compare py/accel.py (no chaining) with py/hybrid.py at every visit of the left end in state B.
usage: python3 check_accel.py LIMIT [MACHINE]   (e.g. 1e60)"""
import sys, accel, hybrid
lim=int(float(sys.argv[1])); m=sys.argv[2] if len(sys.argv)>2 else accel.M48098
H={t:c for t,c in hybrid.events(lim,machine=m)}
mine={}
for t,s in accel.events(lim,m,chain=False): mine[t]=s.rle()
bad=0
for t,c in H.items():
    c2=' '.join(x for x in c.split()); 
    # hybrid rle starts at lo (head); strip trailing zeros
    p=c.split()
    while p and p[-1].startswith('0'): p.pop()
    if t not in mine or mine[t]!=' '.join(p):
        bad+=1
        if bad<4: print('MISMATCH',t,' '.join(p)[:120],'|',mine.get(t,'(none)')[:120])
print(len(H),'hybrid events,',len(mine),'accel events,',bad,'mismatches')

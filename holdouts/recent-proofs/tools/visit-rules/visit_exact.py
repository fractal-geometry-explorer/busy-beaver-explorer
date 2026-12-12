"""Check the exact visit rule set of busycoq #152-#155 (letters D=1100, o=0110, i=0010) on every machine,
for every entry/exit state pair and both sides. Prints machines satisfying >= 5 of the 6 call-on-X rules.
Usage: python3 visit_exact.py LIST, where LIST has one "machine decision" pair per line."""
import sys, itertools
sys.path.insert(0,'.')
from visit_screen import parse, visit
R=[('01','00',0),('000','011',0),('0010','0110',1),('1100','1100',2),('00110','01100',1),('0011100','0110110',1)]
st=dict(l.split() for l in open(sys.argv[1]))
for tm in st:
    T=parse(tm); best=None
    for F,B,inw in itertools.product(range(6),range(6),(1,-1)):
        ok=[]
        for a,b,k in R:
            r=visit(T,tuple(map(int,a)),F,B,inw)
            ok.append(r==(tuple(map(int,b)),k))
        if best is None or sum(ok)>sum(best[0]): best=(ok,'ABCDEF'[F],'ABCDEF'[B],'R' if inw==1 else 'L')
    if sum(best[0])>=5: print(tm, st[tm], sum(best[0]), best[1:], ''.join('1' if x else '0' for x in best[0]))

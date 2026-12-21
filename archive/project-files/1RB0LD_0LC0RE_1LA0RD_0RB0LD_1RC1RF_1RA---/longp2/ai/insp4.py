import sys; sys.path.insert(0,'/tmp/w/ai3')
from ai3 import *
Tr=int(sys.argv[1]); rows=sys.argv[2:]
def show(O):
    for s,tr in sorted(O.g.items(),key=lambda x:str(x[0])):
        print('  ',s,{c:sorted(((a,n) for a,n in o),key=str) for c,o in tr.items()})
B=end_aware(ROWS[rows[0]][2],Tr)
for r in rows:
    raw=compose(r,B); k,B=norm(raw); print(r,len(B.g))
show(B)

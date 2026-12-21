# usage: dump.py B kL,kR gL,gR REPS learnN out
import sys
sys.path.insert(0,'/tmp/w/abs'); sys.path.insert(0,'/tmp/w/mac')
out=sys.argv[6]
sys.argv=['x']+sys.argv[1:6]
import absint as A
from macro import Mac
A.GR=A.learn(int(sys.argv[5]),13); A.build_index()
def rs(r): return '$' if r=='$' else r[0]+str(r[1])
m=Mac()
while not (m.mode[0]=='mac'): m.step()
for _ in range(int(__import__("os").environ.get("NSTART","50"))): m.step()
while m.mode[0]!='mac': m.step()
zL=('$',)*(A.GS['L']-1); zR=('$',)*(A.GS['R']-1)
l0=A.side_from_cells(list(reversed(m.L)),zL,'L')[0]; r0=A.side_from_cells(list(reversed(m.R)),zR,'R')[0]
with open(out,'w') as f:
    f.write('START %s %s %s\n'%(m.mode[1],' '.join(map(rs,l0[0]))+' | '+' '.join(map(rs,l0[1])),' '.join(map(rs,r0[0]))+' | '+' '.join(map(rs,r0[1]))))
    for g in sorted(A.GR,key=str): f.write('G '+g[0]+' '+' '.join(map(rs,g[1:]))+'\n')
print(len(A.GR))

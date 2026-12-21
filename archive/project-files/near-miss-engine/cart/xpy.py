import sys,collections
sys.path.insert(0,'/tmp/w/abs'); sys.path.insert(0,'/tmp/w/mac')
N=int(sys.argv[1])
sys.argv=['x','8','14,14','10,10','3','300000']
import absint as A
from macro import Mac
A.GR=A.learn(300000,13); A.build_index()
def rs(r): return '$' if r=='$' else r[0]+str(r[1])
def ss(s): return ' '.join(map(rs,s[0]))+(' ' if s[0] else '')+'|'+''.join(' '+rs(x) for x in s[1])
m=Mac()
while not (m.mode[0]=='mac'): m.step()
for _ in range(50): m.step()
while m.mode[0]!='mac': m.step()
zL=('$',)*9
st=(m.mode[1], A.side_from_cells(list(reversed(m.L)),zL,'L')[0], A.side_from_cells(list(reversed(m.R)),zL,'R')[0])
seen={st}; todo=collections.deque([st]); i=0
fin=open('in.txt','w'); fo=open('py.out','w')
import random; random.seed(1)
while todo and i<N:
    c=todo.popleft(); i+=1
    s,stk=A.succ(c)
    line='%s %s %s'%(c[0],ss(c[1]),ss(c[2]))
    fin.write(line+'\n'); fo.write('IN '+line+'\n')
    if stk: fo.write('STUCK\n')
    for o in sorted('%s %s %s'%(n[0],ss(n[1]),ss(n[2])) for n in set(s)): fo.write('  '+o+'\n')
    l=list(s); random.shuffle(l)
    for n in l:
        if n not in seen: seen.add(n); todo.append(n)

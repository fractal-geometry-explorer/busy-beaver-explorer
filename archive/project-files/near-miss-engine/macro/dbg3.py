import sys,time,collections,signal
sys.argv=['x']+sys.argv[1:]
import absint as A
A.GR=A.learn(int(sys.argv[5]),13); A.build_index()
from macro import Mac
m=Mac()
while not (m.mode[0]=='mac'): m.step()
for _ in range(50): m.step()
while m.mode[0]!='mac': m.step()
z=('$',)*(A.G-1)
st=(m.mode[1], A.side_from_cells(list(reversed(m.L)),z,'L')[0], A.side_from_cells(list(reversed(m.R)),z,'R')[0])
seen={st}; par={st:None}; todo=collections.deque([st]); it=0
class TO(Exception): pass
def h(*a): raise TO
signal.signal(signal.SIGALRM,h)
while todo and it<int(sys.argv[6]):
    c=todo.popleft(); it+=1
    if it%100==0: A.build_index()
    signal.alarm(5)
    try: s,stk=A.succ(c)
    except TO: print('SLOW',c); break
    signal.alarm(0)
    if stk:
        print('STUCK',stk[0]); x=c; ch=[]
        while x is not None and len(ch)<8: ch.append(x); x=par[x]
        for y in reversed(ch): print('   ',y)
        break
    for n in s:
        if n not in seen: seen.add(n); todo.append(n); par[n]=c
print(it,len(seen),len(todo),len(A.GR),"deadpops",len(A.DEADPOP),A.DEADPOP[:3])

import sys,collections,time,pickle,resource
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
seen={st}; par={}; todo=collections.deque([st]); it=0; t0=time.time(); LIM=int(sys.argv[6])
while todo and it<LIM:
    c=todo.popleft(); it+=1
    s,stk=A.succ(c)
    if stk:
        print('STUCK',stk[0]); x=c; ch=[]
        while x is not None and len(ch)<10: ch.append(x); x=par.get(x)
        for y in reversed(ch): print('   ',y)
        break
    for n in s:
        if n not in seen: seen.add(n); todo.append(n)
    if it%50000==0: print(it,len(seen),len(todo),len(A.GR),'new',len(A.NEWG),'%.0fs'%(time.time()-t0),'rss %dMB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//1024),flush=True)
print('END',it,len(seen),len(todo),len(A.GR),'CLOSED' if not todo else '')
pickle.dump(A.GR,open('GR_final.pkl','wb'))

import sys; sys.path.insert(0,'/tmp/w/mac'); from macro import *
import collections
m=Mac(); N=int(sys.argv[1]); kinds=collections.Counter(); ex={}
cur=None
for it in range(N):
    if m.mode[0]=='mac':
        r=m.find()
        if r is None:
            md=m.mode[1]
            key=(md,''.join(str(g(m.L,i)) for i in range(10)),''.join(str(g(m.R,i)) for i in range(10)))
            cur=[key,0,it]
    m.step()
    if m.halt: print('HALT',m.halt); break
    if m.mode[0]=='raw' and cur: cur[1]+=1
    if m.mode[0]=='mac' and cur:
        k=(cur[0],cur[1]); kinds[k]+=1; ex.setdefault(k,cur[2]); cur=None
for k,v in sorted(kinds.items(),key=lambda x:-x[1]): print(v,ex[k],k)
print(m.rule)
print('tape len',len(m.L)+len(m.R))

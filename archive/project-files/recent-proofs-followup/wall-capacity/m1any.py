import sys,random,collections
sys.path.insert(0,'/home/user/busy-beaver-explorer/holdouts/1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC/py')
import zonemap as Z
random.seed(int(sys.argv[2])); c=collections.Counter(); ex={}
for t in range(int(sys.argv[1])):
    L=random.randint(1,int(sys.argv[3]))
    W=tuple([1]+[random.randint(0,1) for _ in range(L-1)])  # nearest head first; W[0]=1 next to head
    for p in (0,1):
        r=Z.step_map(W,10**6+p)
        k=r[0] if len(r)==1 else 'ok'
        c[k]+=1; ex.setdefault(k,[]).append((Z.show(W),p))
print(c); print({k:v[:5] for k,v in ex.items()})

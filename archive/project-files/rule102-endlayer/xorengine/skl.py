from cl import *
import collections
seen=pickle.load(open('seen3_1M.pkl','rb'))
def sk(t):
    out=[]
    for x in t[:-4]:
        c=C(x)
        if c in ('1','o1','o3'):
            if not out or out[-1]!='S': out.append('S')
        else: out.append(c)
    return ' '.join(out)
K=collections.Counter(sk(t) for t in seen)
print(len(K))
L=sorted(K,key=lambda k:(-len(k.split()),-K[k]))
for k in L[:40]: print(K[k],k)

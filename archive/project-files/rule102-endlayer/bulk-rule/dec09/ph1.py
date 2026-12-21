from load import *
import collections
d=pickle.load(open('/mnt/project-files/rule102-endlayer/seen300k.pkl','rb'))
C=collections.Counter(); B=collections.Counter()
for t in d:
    body=t[:-1]
    seq=[]
    for i,x in enumerate(body):
        p=ph(x)
        if p!=0 or not regular(x): seq.append((i, fmt((x,)), p))
    # cumulative phase
    tot=sum(ph(x) for x in body)%4
    C[tot]+=1
    s=tuple(p for _,_,p in seq)
    B[s]+=1
print(C)
for k,v in B.most_common(40): print(v,k)
print(len(B))

from load import *
import collections
d=pickle.load(open('/mnt/project-files/rule102-endlayer/seen300k.pkl','rb'))
C=collections.defaultdict(collections.Counter)
for t in d:
    cum=0
    for i,x in enumerate(t[:-1]):
        m,s=x
        cls = 'odd' if regular(x) else ('even' if (s==3 and m%2==0) else fmt((x,)) if m<=3 else f"{'E' if m%2==0 else 'O'}_{s}")
        if len(t)-1-i<=6: cls='END:'+cls
        C[cls][(cum%4, i%2)]+=1
        cum+=ph(x)
for k in sorted(C, key=lambda k:-sum(C[k].values()))[:30]:
    print(k, sum(C[k].values()), dict(C[k]))

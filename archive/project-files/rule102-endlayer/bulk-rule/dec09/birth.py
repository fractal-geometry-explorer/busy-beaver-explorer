from load import *
import collections
seen=pickle.load(open('seen1000000.pkl','rb'))
ones=[t for t in seen if (1,0) in t and len(t)-t.index((1,0))==2]
F=collections.Counter(); W=collections.Counter()
for t in ones:
    i=t.index((1,0))
    # window: from 4 tokens before 1_0
    w=t[i-3:]; left=t[:i-3]
    # front: up to last non-regular in left
    j=max([k for k,x in enumerate(left) if not regular(x)],default=-1)
    front=left[:j+1]; sea=left[j+1:]
    F[(fmt(front), len(sea))]+=1; W[fmt(w)]+=1
for k,v in sorted(F.items(),key=lambda kv:-kv[1]): print(v,k)
print(W)

import pickle,collections
from g import *
seen=pickle.load(open('bfs300000.pkl','rb'))
ev=lambda x:x[1]==3 and x[0]%2==0
gaps=collections.Counter(); trip=collections.Counter(); ex={}
for t in seen:
    idx=[i for i,x in enumerate(t) if ev(x) or x[1]==END and x[0]%2==0]
    for a,b in zip(idx,idx[1:]): gaps[b-a]+=1
    for a,b,c in zip(idx,idx[1:],idx[2:]):
        trip[c-a]+=1
        if c-a<=5 and c-a not in ex: ex[c-a]=fmt(t)
print('gap between consecutive evens',sorted(gaps.items())[:12])
print('span of 3 consecutive evens',sorted(trip.items())[:12]); print(ex)

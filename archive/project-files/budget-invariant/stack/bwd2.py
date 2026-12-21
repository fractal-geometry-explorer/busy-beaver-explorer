import pickle
from collections import Counter, defaultdict
nxt=pickle.load(open('bwd_nxt.pkl','rb'))
U=set(nxt)
def canon(c):
    s,r=c
    while len(s)>1 and s[-1]==(0,0): s=s[:-1]
    return (s,r)
bad=set(c for c,o in nxt.items() if o=='HALT')
print('halt',len(bad), Counter(o if isinstance(o,str) else 'ok' for o in nxt.values()))
pred=defaultdict(list)
for c,o in nxt.items():
    if isinstance(o,tuple): pred[canon(o)].append(c)
dang=set(bad); fr=list(bad)
while fr:
    x=fr.pop()
    for p in pred.get(canon(x),[]):
        if p not in dang: dang.add(p); fr.append(p)
print('dangerous',len(dang))
# blank-right configs that are dangerous?
print('blank-right dangerous', [c for c in dang if c[1]==()][:10])
# features
F=Counter((c[0][0], c[0][1] if len(c[0])>1 else None, c[1][:2]) for c in dang)
for k,v in sorted(F.items(), key=lambda x:-x[1])[:60]: print(k,v)
pickle.dump(dang,open('dang.pkl','wb'))

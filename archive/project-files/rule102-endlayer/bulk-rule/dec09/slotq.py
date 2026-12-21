from cl import *
import collections
seen=pickle.load(open('seen3_1M.pkl','rb'))
def slots(t):
    s=[];i=0
    while i<len(t):
        s.append(0)
        if regular(t[i]) and i+1<len(t): s.append(1); i+=2
        else: i+=1
    return s
c=collections.Counter()
for t in seen:
    w=word(t); sl=slots(t)
    for i in range(len(t)-6):
        if w[i] in ('e2','e0') and w[i+1]=='1' and w[i+2] in ('3_0','3_2'): c[(w[i],sl[i],w[i+2],fmt(t))]+=1
for k,v in list(c.items())[:20]: print(v,k)
print(collections.Counter((k[1]) for k in c.elements()))

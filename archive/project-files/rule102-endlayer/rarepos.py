import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END
seen = pickle.load(open('seen300k.pkl','rb'))
c = collections.Counter(); ex={}
for t in seen:
    n=len(t)
    for i,(m,s) in enumerate(t):
        if s in (3,END) or (m,s) in ((3,0),(3,2)): continue
        k=(m,s,min(i,4),min(n-1-i,6))
        c[k]+=1; ex.setdefault(k,fmt(t))
for k,v in sorted(c.items()): print(k,v,ex[k])

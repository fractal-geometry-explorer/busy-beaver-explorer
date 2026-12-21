import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
def tags(t):
    out=[];slot=0
    for x in t:
        if slot==0:
            if regular(x): out.append('f'); slot=1
            else: out.append('d')
        else: out.append('s'); slot=0
    return out
c=collections.Counter(); ex={}
for t in seen:
    tg=tags(t)
    for i,x in enumerate(t):
        if x[1]==3 and x[0]%2==0 and tg[i]=='d':
            r=x[0]%4; j=i+1; n=0
            while j<len(t) and regular(t[j]) and t[j][0]%4==3: j+=1; n+=1
            term = 'END' if j>=len(t) else (('o1mod4' if regular(t[j]) else fmt((t[j],))))
            k=(r,min(n,6),term)
            c[k]+=1; ex.setdefault(k,fmt(t[i:]))
for k,v in sorted(c.items()): print(k,v,'   ',ex[k][:70])

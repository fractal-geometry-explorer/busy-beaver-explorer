import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
F=int(sys.argv[1]); Z=int(sys.argv[2])
def cls(x):
    m,s=x
    if s==3: return ('o' if m%2 else 'e')+('1' if m==1 else '')
    return f'{m}_{s}' if s!=END else f'{m}$'
def tag(t):
    out=[];slot=0
    for x in t:
        if slot==0:
            if regular(x): out.append('f'); slot=1
            else: out.append('d')
        else: out.append('s'); slot=0
    return out
c=collections.Counter(); ex={}
for t in seen:
    tg=tag(t)
    for i in range(F, len(t)-Z-1):
        k=(cls(t[i])+tg[i], cls(t[i+1])+tg[i+1])
        c[k]+=1; ex.setdefault(k,fmt(t))
for k,v in sorted(c.items()): print(k,v,'   ',ex[k][:80])

import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
W=int(sys.argv[1])
def ab(x):
    m,s=x
    if s==3: return ('1' if m==1 else 'o') if m%2 else ('2' if m==2 else 'e')
    return f'{m}_{s}' if s!=END else f'{m}$'
def tag(t):
    out=[];slot=0
    for x in t:
        if slot==0:
            if regular(x): out.append(ab(x)+'.f'); slot=1
            else: out.append(ab(x)+'.d')
        else: out.append(ab(x)+'.s'); slot=0
    return out
c=collections.Counter()
for t in seen:
    if any(x==(1,0) for x in t):
        tg=tag(t); i=max(j for j,x in enumerate(t) if x==(1,0))
        c[' '.join(tg[max(0,i-W):])]+=1
for k,v in sorted(c.items(),key=lambda x:-x[1]): print(v,k)

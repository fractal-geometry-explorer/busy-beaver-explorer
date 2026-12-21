import sys, pickle, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1LE_0LC0RF_1RD0LB_1RE1RD_1RA0RC_1LB---/py')
from endlayer import fmt, END, regular
seen = pickle.load(open('seen300k.pkl','rb'))
def ab(x):
    m,s=x
    if s==3: return ('o1' if m==1 else 'o') if m%2 else 'e'
    return f'{m}_{s}' if s!=END else f'{m}$'
def tag(t):
    out=[];slot=0
    for x in t:
        if slot==0:
            if regular(x): out.append(ab(x)+'f'); slot=1
            else: out.append(ab(x)+'d')
        else: out.append(ab(x)+'s'); slot=0
    return out
mx=collections.defaultdict(lambda:[0,99,0,None])
for t in seen:
    tg=tag(t); n=len(t)
    for i in range(n-1):
        k=(tg[i],tg[i+1]); d=n-2-i
        r=mx[k]; r[2]+=1
        if d>r[0] and i>=2: r[0]=d; r[3]=fmt(t)
        r[1]=min(r[1],i)
for k,(d,f,c,ex) in sorted(mx.items(),key=lambda x:x[1][0]): print(k,'maxdist(i>=2)',d,'minidx',f,'count',c,'  ',(ex or '')[:80])

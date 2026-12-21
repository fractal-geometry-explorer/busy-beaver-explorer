from load import *
import collections
seen=pickle.load(open('seen1000000.pkl','rb'))
def slots(t):
    # slot of each token: walk pairs: first slot token; if it's regular odd and next exists, next is second slot
    s=[];i=0
    while i<len(t):
        s.append(0)
        if regular(t[i]) and i+1<len(t):
            s.append(1); i+=2
        else: i+=1
    return s
C=collections.Counter(); ex={}
for t in seen:
    sl=slots(t)
    for i,x in enumerate(t):
        if x==(3,0) and i>0:
            nxt=t[i+1] if i+1<len(t) else None
            nk='e' if nxt and nxt[1]==3 and nxt[0]%2==0 else ('$' if nxt and nxt[1]==END else 'o' if nxt and regular(nxt) else fmt((nxt,)))
            pv=t[i-1]; pk=fmt((pv,)) if pv[0]<=3 or not regular(pv) else ('o1' if pv[0]%4==1 else 'o3')
            k=(sl[i], pk, nk, 'end' if len(t)-i<=3 else 'mid')
            C[k]+=1
            if k not in ex: ex[k]=fmt(t)
for k,v in sorted(C.items(), key=lambda kv:-kv[1]): print(v,k,ex[k])

from load import *
import collections
seen=pickle.load(open('seen1000000.pkl','rb'))
C=collections.Counter(); P=collections.Counter(); ex=collections.defaultdict(list)
def cl(x):
    if regular(x): return 'o%d'%(x[0]%4)
    if x[1]==3 and x[0]%2==0: return 'e%d'%(x[0]%4)
    if x[1]==END: return '$'
    return fmt((x,))
for t in seen:
    for i in range(len(t)-1):
        if t[i]==(3,0) and regular(t[i+1]):
            ctx=' '.join(cl(x) for x in t[max(0,i-2):i+4])
            k=(i, len(t)-i)
            P[(min(i,5), min(len(t)-i,8))]+=1
            C[ctx]+=1
            if len(ex[ctx])<2: ex[ctx].append(fmt(t))
print(sorted(P.items()))
for k,v in C.most_common(25): print(v,k, ex[k][0])

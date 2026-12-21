from load import *
import collections
seen=pickle.load(open('seen1000000.pkl','rb'))
def cl(x):
    if x[1]==3 and x[0]%2==0: return 'e%d'%(x[0]%4)
    if x[1]==END: return fmt((x,))
    return fmt((x,))
K=collections.Counter(); NP=collections.Counter()
for t in seen:
    s=[];
    for x in t:
        if regular(x):
            if not s or s[-1]!='S': s.append('S')
        else: s.append(cl(x))
    K[' '.join(s)]+=1
    NP[sum(1 for x in t[:-1] if not regular(x))]+=1
print(len(K), sorted(NP.items()))
for k,v in K.most_common(60): print(v,k)

# signature of phase events: (consumed s levels, consumed r entries, produced s, produced r)
import pickle, random, sys
from tab import run
from collections import Counter
S=pickle.load(open('wph_1.pkl','rb'))+pickle.load(open('wph_2.pkl','rb'))
# S has only s[:4]; re-run with s[:4]+deep sentinel levels so we can diff
SENT=[(7,101),(8,102),(9,103)]
R0=[(1,201),(1,202)]  # sentinel r entries? use big distinct values
cf=[(list(s)+SENT, list(r)+[201,202]) for s,r in S]
out=run(cf)
sig=Counter(); ex={}
def common_suffix(a,b):
    k=0
    while k<min(len(a),len(b)) and a[-1-k]==b[-1-k]: k+=1
    return k
for (s,r),o in zip(cf,out):
    if isinstance(o,str): sig[o]+=1; continue
    s2,r2=o
    ks=common_suffix(s,s2); kr=common_suffix(r,r2)
    key=(len(s)-ks,len(r)-kr,len(s2)-ks,len(r2)-kr)
    sig[key]+=1; ex.setdefault(key,[]).append(((s[:len(s)-ks],r[:len(r)-kr]),(s2[:len(s2)-ks],r2[:len(r2)-kr])))
for k,v in sig.most_common(): print(v,k, ex[k][0] if k in ex else '')

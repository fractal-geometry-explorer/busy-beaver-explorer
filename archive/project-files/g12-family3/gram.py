from ov import *
from collections import Counter
def tokens(log):
    out=[]; cur=''
    for (h,s,c) in log:
        sc=s+c
        if sc in ('F1','D1'):
            if cur: out.append(cur); cur=''
            if out and out[-1].startswith(sc+'*'): out[-1]=sc+'*'
            else: out.append(sc+'*')
        else:
            cur+=sc+' '
    if cur: out.append(cur)
    return out
if __name__=='__main__':
    C=Counter(); ex={}
    for i in range(len(J)):
        r=find_overflow(i,60)
        if not r: continue
        j,B,e,t0,tp,log,end=r
        for tk in tokens(log):
            if '*' not in tk: C[tk.strip()]+=1
    for k,v in C.most_common(): print(v,k)

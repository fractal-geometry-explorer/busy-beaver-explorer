import pickle,math
from ws import *
w,v=pickle.load(open('w36.pkl','rb'))
s=''.join(w[:8000])
for n in [4,6,8,10,12,14,16,20,24]:
    fs=set(s[i:i+n] for i in range(len(s)-n))
    print(n,len(fs),'%.3f'%(math.log2(len(fs))/n))
from collections import Counter
c=Counter(s[200:8000]); print(c, 'digit density',(c['o']+c['i'])/sum(c.values()))
x=v; ones=0; N=3000; seq=[]
for k in range(N):
    x*=2
    if x>=1: ones+=1; x-=1; seq.append(1)
    else: seq.append(0)
print('delta* ones fraction',ones/N, 'first 1000', sum(seq[:1000])/1000,'1000-2000',sum(seq[1000:2000])/1000)

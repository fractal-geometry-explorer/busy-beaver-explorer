import sys, pickle, re, random, time
from collections import Counter
sys.path.insert(0,'.')
import vxrec as vx
from vxu import VXU
from zparse import zparse
F='0011100'+'1100'*8+'0110'+'0'+'1'+'0110'*11+'0'
E0,E1=int(sys.argv[1]),int(sys.argv[2]); SAMP=int(sys.argv[3])
x=VXU(vx.M1); x.start()
while x.round_no<4*E0: x.round()
fr={}; wid=Counter(); ctx={'b':0,'e':0,'n':0}
def core(t):
    idx=[j for j,c in enumerate(t) if c not in 'Doi' and j>0]
    if not idx: return 'none'
    lo,hi=idx[0],idx[-1]
    c=''.join(t[max(1,lo-1):hi+2])+('$' if hi+2>=len(t) else '')
    return re.sub(r'(D|o|i)\1+', lambda m: m.group(1)+'+', c)
def hook(i):
    b=ctx['b']; t=x.t
    if i<b:
        j=i
        while t[j:j+5]==[0,0,1,1,0] and j+5<b: j+=5
        f=''.join(map(str,t[j:b]))
        if f not in fr: fr[f]=ctx['e']
    else:
        ctx['n']+=1
        if ctx['n']%SAMP==0:
            body=''.join(map(str,t[b:])).rstrip('0')
            wid[core(zparse(body)[1])]+=1
x.hook=hook
t0=time.time()
per={}
while x.round_no<4*E1:
    if x.round_no%4==0:
        w=x.word(); m=0
        while w.startswith('00110',5*m): m+=1
        assert w[5*m:5*m+90]==F
        ctx['b']=5*m+90; ctx['e']=x.round_no//4
    else: ctx['b']+=1
    x.round()
    print('round',x.round_no,'fronts',len(fr),'%.0fs'%(time.time()-t0),flush=True)
pickle.dump((fr,wid),open('ufronts_%d_%d.pkl'%(E0,E1),'wb'))
print(Counter(fr.values()))
for k,c in wid.most_common(): print(c,k)

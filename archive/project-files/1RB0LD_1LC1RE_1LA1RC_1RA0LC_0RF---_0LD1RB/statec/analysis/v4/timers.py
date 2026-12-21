import pickle,sys,math
ARG=sys.argv[1:]; sys.argv=['x']
sys.path.insert(0,'/tmp/w/statec/eng'); sys.path.insert(0,'/tmp/w')
from digits import *
st=pickle.load(open(ARG[0],'rb')); c=st['c'] if isinstance(st,dict) else st
k,d,rest=bcfg(c)
print('state',c[2],c[3],'left runs',len(c[0]),'front k bits',k.bit_length() if k else 0,'ndig',len(d),'rest',[(''.join(map(str,w)),n) for w,n in rest][:3])
N=len(d); rows=[]
for i,(p,n) in enumerate(d):
    kk=N-i  # 1 = far end
    T=n/4**(kk-1)
    rows.append((T,kk,p,n))
for T,kk,p,n in sorted(rows)[:25]: print('k=%d %s log10n=%.2f T=%.4g'%(kk,p,math.log10(n) if n else -1,T))
print('phases near->far first 30:',[p for p,n in d[:30]])

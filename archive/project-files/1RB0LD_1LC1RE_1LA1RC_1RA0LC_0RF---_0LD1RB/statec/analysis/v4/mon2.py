import sys,os,pickle
ARG=sys.argv[1:]; sys.argv=['x']
sys.path.insert(0,'/tmp/w')
from driver2 import *
from digits import bcfg
c=pickle.load(open(ARG[0],'rb'))['c']; n=0; out=[]
while n<int(ARG[1]):
    res,cmds,c=drive2(c,1); n+=len(cmds)
    if res!='MAXCMDS': print('RES',res,n,flush=True); break
    for cm in cmds:
        if cm[0]=='b':
            ts=[t for segs in cm[2] for (tl,xs) in segs for t in tl]
            if len(ts)>=300 and ts[0]>10**200:
                k,d,_=bcfg(c); out.append((n,k,d,c[0])); N=len(d)
                print(n,'N=%d'%N,' '.join('%s:%.5g'%(p,x/4**(N-i-2)) for i,(p,x) in enumerate(d[:16])),flush=True)
                pickle.dump(out,open('mon2.pkl.tmp','wb')); os.replace('mon2.pkl.tmp','mon2.pkl')

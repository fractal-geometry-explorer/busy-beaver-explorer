"""Real era ends of the run, with N's lowest base-3 digits replaced by the dangerous block 0^a 1 2^b 1: does the
change of era halt?"""
import sys, json
sys.path.insert(0,'.')
from feat import parse_show
from erasweep import one
from wordchain import ptab
M=sys.argv[1]; d=json.load(open(sys.argv[2])); tr=ptab(M)
import collections; C=collections.Counter(); H=[]
for idx,r in enumerate(d['eras'][int(sys.argv[3]):int(sys.argv[4])]):
    n,nw,ws=parse_show(r['last'])
    words=[[(v>>j)&1 for j in range(k)] for v,k in ws]
    for a in (0,1,2):
        for b in (1,2,3):
            blk=[0]*a+[1]+[2]*b+[1]; L=len(blk)
            if nw<=L: continue
            hi=n//3**L; n2=hi*3**L+sum(x*3**i for i,x in enumerate(blk))
            res,_=one(tr,n2,nw,words,budget=10**7,maxev=5)
            C[res]+=1
            if res=='halt': H.append((idx,a,b,r['last'][-120:]))
print(C)
for h in H[:20]: print(h)

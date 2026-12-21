import sys,itertools,collections
sys.path.insert(0,'/home/user/bbe/holdouts/1RB0LF_1RC1RB_0RD0RC_1LE1LF_1LD---_0LB1LA/py')
import phasemap as P
orig=P.full_sweep; cnt=collections.Counter(); smallK=collections.Counter()
def fs(w,K,Z):
    r=orig(w,K,Z)
    if K<12: smallK[K]+=1
    if r[2]==1 and r[1]>K:
        s=''.join(map(str,w[-8:])); cnt[(K,Z%4,s)]+=1
    return r
P.full_sweep=fs
for n,t,K,Z,w,c in P.phases():
    if n>=int(sys.argv[1]): break
print("small K seen:",dict(smallK))
for k,v in sorted(cnt.items(),key=lambda x:-x[1]): print(v,k)

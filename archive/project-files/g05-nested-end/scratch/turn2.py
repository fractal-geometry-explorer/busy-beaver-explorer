import sys,random,re
from tm import *
from collections import Counter
def runturns(t,p,st,maxn,cb,K=12):
    n=0; mx=p; snap=None; armed=True
    while n<maxn:
        if p<60: t[:0]=[0]*1000; p+=1000; mx+=1000
        if p>=len(t)-60: t.extend([0]*1000)
        b=t[p]; x=TT[st][b]
        if x is None: cb(n,"HALT",None); return
        if p>=mx or not armed:
            if p>mx or not armed: mx=p; snap=(n,st,t[p-10:p],t[p:p+16],p); armed=True
        w,mv,ns=x; t[p]=w;p+=mv;st=ns;n+=1
        if armed and p<mx-K:
            if cb(n,"TURN",snap,t)=="stop": return
            armed=False
    return
if __name__=="__main__":
    C=Counter()
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
    def cb(n,kind,snap,t=None):
        if kind=="HALT": print("HALT"); return "stop"
        nn,st,l,r,p=snap
        key="".join(map(str,l))+" "+"ABCDEF"[st]+">"+"".join(map(str,r))
        C[key]+=1
    for trial in range(300):
        j=random.randint(0,3); m=random.randint(1,14)
        ds=[1]+[random.choice([1,1,1,3,5,7,9]) for _ in range(m-1)]
        t,p,st=build(6*j+6,ds)
        runturns(t,p,st,400000,cb)
    for k,c in C.most_common(): print(c,k)

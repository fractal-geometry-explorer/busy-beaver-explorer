import random, sys, collections
from rules import *
CAN={'R':('E',1,0,0),'L':('B',1,1,0),'J':('C',1,1,0)}
def chk(rname,trials,maxp=6,lgen=None):
    bad=[];st=collections.Counter()
    for tr in range(trials):
        n,m,k,b=random.randint(0,maxp),random.randint(0,maxp),random.randint(1,maxp),random.randint(0,maxp)
        lX,mX,rX,lY,mY,rY,ov=RULES[rname](n,m,k,b)
        lbase=rb(60) if lgen is None else lgen(); rbase=rb(60) if lgen is None else lgen()
        if ov=='zero': lbase=[0]*60
        if ov=='rzero': rbase=[0]*60
        ANCHOR_L[0]=(ov=='rzero')
        X=mat(lbase,lX,mX,rX,rbase); Y=mat(lbase,lY,mY,rY,rbase)
        f,s=run_match(OSRC,Oopt(X[0],X[1],CAN[mX]),{'y':Oopt(Y[0],Y[1],CAN[mY])},maxs=50000)
        if 'y' not in f: bad.append((n,m,k,b,s))
        st[s]+=1
    return bad,st
random.seed(int(sys.argv[2]) if len(sys.argv)>2 else 3)
T=int(sys.argv[1])
for r in RULES:
    bad,st=chk(r,T)
    print('%-15s fails %d/%d'%(r,len(bad),T), bad[:4])

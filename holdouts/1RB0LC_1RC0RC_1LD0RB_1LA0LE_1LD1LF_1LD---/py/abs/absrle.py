import sys; import os; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'..'))
from counter import canon, simulate
from absm import step
from collections import Counter
def toks(items,a,b):
    t=[]
    for x in items:
        if x=='M': t+= [('0',1),('0',1),('1',1)]
        elif x=='I': t+= [('1',1)]
        elif x[0]=='Y': t+= [('10',x[1]),('1',1)]
        else:
            k,u,v=x; t+=[('10',u)]+([('0',1),('0',1)] if k==0 else [])+[('01',v)]
    t+=[('10',a),('0',1),('0',1),('0',1),('10',b)]
    t=canon(t)
    while t and t[0][0]=='0': t=t[1:]
    return t
def isK(L):
    i=len(L)-1
    if i>=0 and L[i][0]=='10': i-=1
    return i>=2 and L[i]==('0',1) and L[i-1]==('0',1) and L[i-2]==('0',1)
def stopf(L,R,q,c,steps): return steps>0 and q=="B" and not R and c==0 and isK(canon(L))
def oracle(items,a,b):
    r=simulate(toks(items,a,b),[],'B',0,stopf)
    if r[0]=='HALT': return 'HALT'
    return canon(r[0])
def fmtI(items,a,b):
    def n(x): return str(x) if x<10**6 else '2^%d'%x.bit_length()
    return ' '.join(x if isinstance(x,str) else ('Y%s'%n(x[1]) if x[0]=='Y' else ('d%d(%s,%s)'%(x[0],n(x[1]),n(x[2])))) for x in items)+' | a=%s b=%s'%(n(a),n(b))
def rtoks(L):
    return ' '.join((w if n==1 else '%s^%d'%(w,n)) for w,n in L)
def absrun(st,N,show=lambda n,r,st:True):
    c=Counter()
    for n in range(N):
        try: out=step(*st)
        except NotImplementedError as e:
            print('STOP at',n,'NI',e,'\n  state',fmtI(*st)); print('  real ->',rtoks(oracle(*st))); return c,st
        real=oracle(*st)
        if real!=toks(*out[:3]):
            print('MISMATCH at',n,out[3],'\n  state',fmtI(*st),'\n  model',fmtI(*out[:3]),'\n  real ',rtoks(real) if real!='HALT' else real); return c,st
        c[out[3]]+=1
        if show(n,out[3],out[:3]): print(n,out[3],fmtI(*out[:3])[:300])
        st=out[:3]
    return c,st
if __name__=='__main__':
    print(absrun((eval(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3])),int(sys.argv[4]),lambda n,r,st:r!='carry')[0])

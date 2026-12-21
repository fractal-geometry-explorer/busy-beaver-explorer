import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import fstep, split
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
def wallpos(s):
    for i,x in enumerate(s):
        if x[0]==1 and x[1]==1: return i
    return None
snaps=[]
for n in range(400):
    t,s=split(it); w=wallpos(s)
    if w is not None and len(snaps)<6: snaps.append((n,len(t),w,list(s)))
    it,a,b,r,k=fstep(it,a,b)
for (n1,t1,w1,s1),(n2,t2,w2,s2) in zip(snaps,snaps[1:]):
    print('cycle',n1,'->',n2,'wall at run idx',w1,w2,'run len',len(s1),len(s2))
    for m in (10,20,25,30):
        i1=w1+m; i2=w2+m
        if i2<len(s2) and i1+1<len(s1):
            o=s1[i1]; ob=s1[i1+1]; nw=s2[i2]
            print('  depth',m,'old',(o[0],o[1],o[2]),'old below u',ob[1],'new',nw,' new.v-oldbelow.u',nw[2]-ob[1],' new.u-old.v',nw[1]-o[2])

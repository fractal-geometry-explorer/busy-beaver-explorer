import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
OV={'wall','O-M0','O-M1'}
tok=None  # (q, 'u'|'v')
log=[]; born=None; lastbigK=None
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>2**100: lastbigK=K
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    L=len(it)
    it2,a,b,r=step(it,a,b)
    if r in OV:
        if tok is None and n>int(sys.argv[2]):
            tok=(0,'v'); born=n
        elif tok is not None:
            q,w=tok; tok=(q,'u') if w=='v' else (q+1,'v')
    elif r=='drop' and tok is not None:
        pos=L-1-why   # list index of blocker
        qb=L-1-pos
        if qb<tok[0]: tok=(tok[0]-1,tok[1])
    it=it2
    if tok is not None:
        t,s=split(it); d=s[::-1]; q,w=tok
        if q<len(d):
            val=d[q][2] if w=='v' else d[q][1]
            lam=(val<<q).bit_length()-lastbigK.bit_length()
            log.append((n-born,q,w,val.bit_length(),lam))
for x in log[::max(1,len(log)//40)]: print(x)

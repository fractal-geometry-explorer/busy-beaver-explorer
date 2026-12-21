import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
OV={'wall','O-M0','O-M1','O-Z','WM','WM1','O-top','wall-Y','wall-M'}
drops=0; per=collections.Counter(); weak_at_start=None; pairs=[]; Kbits=[]; lens=[]
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>2**100: Kbits.append((n,K.bit_length(),len(ds)))
    if K>0: ds2,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds2[::-1]
    it,a,b,r=step(it,a,b)
    if r in OV:
        if weak_at_start is not None: pairs.append((weak_at_start,drops))
        per[drops]+=1; drops=0
        # count weak digits (lambda_v<1 wrt this K) in the new run
        t,s=split(it); d=s[::-1]; Kr=max(K,1)
        weak_at_start=sum(1 for q,(k,u,v) in enumerate(d) if (v<<q) < Kr)
    elif r=='drop': drops+=1
print('drops per rebuild period:',sorted(per.items()))
c=collections.Counter((min(w,10),d) for w,d in pairs); print('(weak digits at start, drops in period):',sorted(c.items())[:40])
print('big K bits vs run length (first, last):',Kbits[:3],Kbits[-3:])
dif=[kb-L for _,kb,L in Kbits]; print('K bits minus run length: min',min(dif),'max',max(dif))

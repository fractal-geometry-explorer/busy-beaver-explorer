import sys,pickle; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb'))
OV={'wall','O-M0','O-M1'}; kb=[]; lastK=0
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a,b,r=step(it,a,b)
    if r in OV and K>2**100: kb.append(K.bit_length())
# a climb = 2 rebuild periods
import collections; print(collections.Counter(min(x,900)//100 for x in kb))
for w in (1,2,3,5,10,20,50):
    g=max(kb[i+2*w]-max(kb[max(0,i-50):i+1]) for i in range(len(kb)-2*w))
    print('climbs',w,'worst K growth bits',g,'-> per-climb factor 2^(w - g) =',w-g)

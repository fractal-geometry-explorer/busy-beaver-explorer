import sys,pickle,collections; sys.path.insert(0,'py'); sys.path.insert(0,'.')
from fastabs import split, step
from counter import next_special, fast_forward, value
it,a,b=pickle.load(open('abs_A_5000.pkl','rb')); TH=2**30
def cut(it):
    for i,x in enumerate(it):
        if i>=6 and isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH: return i
    return len(it)
Kbig=1; stats=collections.defaultdict(list)
for n in range(int(sys.argv[1])):
    top,seg=split(it); ds=seg[::-1]; X=value(ds); j,why=next_special(ds,X); K=j-1
    if K>2**100:
        Kbig=K; c=cut(it); L=len(it)
        for i in range(c,L):
            q=L-1-i; x=it[i]
            lv=x[2].bit_length()-(K>>q).bit_length(); lu=x[1].bit_length()-(K>>q).bit_length()
            fb=q  # distance from bottom
            band='cut+%d'%min(i-c,5) if i-c<6 else ('bottom%d'%min(fb,30) if fb<30 else 'middle')
            stats[band].append((lv,lu))
    if K>0: ds,a,b,_=fast_forward(ds,a,b,X,K); it=top+ds[::-1]
    it,a,b,r=step(it,a,b)
for k,v in sorted(stats.items()):
    lv=[x[0] for x in v]; lu=[x[1] for x in v]
    print(k,'n',len(v),'log2(v/(K/2^q)) min/median/max',min(lv),sorted(lv)[len(lv)//2],max(lv),' log2(u/(K/2^q)) min/med',min(lu),sorted(lu)[len(lu)//2])

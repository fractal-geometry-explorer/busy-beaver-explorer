import sys,collections
sys.argv=['x','rules']; __file__='halt_evidence.py'
src=open('halt_evidence.py').read().split('it, a, b = start()')[0]
exec(src)
it,a,b=start(); it=trim(it); n=0
stats=collections.Counter(); ex={}
def shape(lst):
    # describe items below the last item < TH: tail of big items as offsets from H
    out=[]
    for x in lst:
        if isinstance(x,tuple) and len(x)==3 and x[1]>=TH and x[2]>=TH:
            out.append('d%d(H%+d,H%+d)'%(x[0],x[1]-H,x[2]-H) if abs(x[1]-H)<TH and abs(x[2]-H)<TH else 'd%d(big)'%x[0])
        elif isinstance(x,tuple) and len(x)==3 and (x[1]>=TH or x[2]>=TH): out.append('d%d(mixed)'%x[0])
    return tuple(out)
while n<300000:
    pre=len(it)
    it2,a2,b2,r,_=fstep(it,a,b)
    sh=shape(it2); stats[(r,sh)]+=1
    ex.setdefault((r,sh),(n,[short(x) for x in it2[-4:]]))
    it=trim(it2); a,b=a2,b2
    if a<H: a=H+a%2
    if b<H: b=H+b%2
    n+=1
for k,v in stats.most_common(40): print(v,k,ex[k])

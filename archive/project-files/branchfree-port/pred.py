import sys,collections
for f in sys.argv[1:]:
    d=open(f,'rb').read()
    c=collections.Counter(d); print(f,len(d),{k:round(v/len(d),3) for k,v in sorted(c.items())})
    for K in (0,2,4,8,12,16):
        tab=collections.defaultdict(collections.Counter); miss=0
        h=b''
        for i in range(len(d)):
            key=d[max(0,i-K):i]
            t=tab[key]
            g=t.most_common(1)[0][0] if t else None
            if g!=d[i]: miss+=1
            t[d[i]]+=1
        print(' history',K,'miss rate',round(miss/len(d),4))

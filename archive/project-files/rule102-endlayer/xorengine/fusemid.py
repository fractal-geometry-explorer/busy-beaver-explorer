from cl import *
import collections
for f,mi in (('seen3_1M.pkl',3),('seen1000000.pkl',0)):
    seen=pickle.load(open(f,'rb'))
    c=collections.Counter(); ex=collections.defaultdict(list)
    for t in seen:
        n=len(t); idx=[i for i,x in enumerate(t[:-1]) if not regular(x)]
        for a,b in zip(idx,idx[1:]):
            sea=t[a+1:b]
            fuse=all(x[0]%4==3 for x in sea)
            k=(C(t[a]),C(t[b]),'fuse' if fuse else 'no', 'end' if n-b<=4 else 'mid', 'empty' if not sea else 'ne')
            c[k]+=1
            if len(ex[k])<2: ex[k].append(fmt(t))
    print('machine',mi)
    for k,v in sorted(c.items(),key=lambda kv:-kv[1]):
        if k[2]=='fuse' and k[3]=='mid': print(v,k,ex[k][0])

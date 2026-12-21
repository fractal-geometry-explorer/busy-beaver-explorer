from cl import *
import collections, itertools
seen=pickle.load(open('seen3_1M.pkl','rb'))
def letters(sea):
    return ''.join('1'+'0'*((m-1)//2) for m,_ in sea)
# context: particles exact (sizes<=8 else class), seas replaced by letter words
D=collections.defaultdict(set)
for t in seen:
    body=t[:-4]; end=t[-4:]
    sk=[]; cur=[]
    segs=[]
    for x in body:
        if regular(x): cur.append(x)
        else:
            segs.append(tuple(cur)); cur=[]; sk.append(x if x[0]<=8 else (('B%d'%(x[0]%4)),x[1]))
    segs.append(tuple(cur))
    key=(tuple(sk),end)
    D[key].add(tuple(letters(s) for s in segs))
# for each key, for each sea slot, collect letter words by length and check completeness
stat=collections.Counter()
for key,S in D.items():
    nseg=len(key[0])+1
    for i in range(nseg):
        byL=collections.defaultdict(set)
        for segs in S: byL[len(segs[i])].add(segs[i])
        for L,ws in byL.items():
            if 1<=L<=6:
                full=2**(L-1)
                stat[(L,'full' if len(ws)==full else 'partial')]+=1
print(sorted(stat.items()))
# coverage with sample counts
D2=collections.defaultdict(collections.Counter)
for t in seen:
    body=t[:-4]; end=t[-4:]
    sk=[]; cur=[]; segs=[]
    for x in body:
        if regular(x): cur.append(x)
        else:
            segs.append(tuple(cur)); cur=[]; sk.append(x if x[0]<=8 else (('B%d'%(x[0]%4)),x[1]))
    segs.append(tuple(cur))
    for i,s in enumerate(segs):
        w=letters(s)
        D2[(tuple(sk),end,i,len(w))][w]+=1
out=collections.Counter(); ex=[]
for k,c in D2.items():
    L=k[3]; n=sum(c.values())
    if 2<=L<=6 and n>=3*2**(L-1) and 1<=k[2]<len(k[0]):
        frac=len(c)/2**(L-1)
        out[(L, round(frac,2))]+=1
        if frac<0.6 and len(ex)<8: ex.append((k[0],fmt(k[1]),k[2],L,n,sorted(c.items(),key=lambda kv:-kv[1])[:6]))
for k in sorted(out): print(k,out[k])
for e in ex: print(e)

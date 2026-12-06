import sys, os, collections, math, json
K=int(os.environ.get('K',32)); MIND=int(os.environ.get('MIND',4)); MAXW=int(os.environ.get('MAXW',6000))
def load(f):
    segs=[[]]
    for line in open(f):
        a=line.split()
        if a[0]=='H': segs.append([]); continue
        if a[0] in('END','HALT','TAPE'): continue
        d=int(a[3])
        if d<MIND: continue
        segs[-1].append((int(a[0]),d))
    return [s for s in segs if len(s)>=K]
def levels(ds):
    v=sorted(set(ds)); lab={}; L=0
    for i,x in enumerate(v):
        if i and x>v[i-1]*1.25 and x-v[i-1]>2: L+=1
        lab[x]=L
    return lab,L+1
def canon(w):
    best=None
    for flip in (0,1):
        out=[]
        for side in (0,1):
            ds=[d for s,d in w if s^flip==side]
            lab,_=levels(ds) if ds else ({},0)
            out.append(lab)
        tok=tuple(((s^flip),out[s^flip][d]) for s,d in w)
        if best is None or tok<best: best=tok
    return best
def periodic(t):
    for p in range(1,9):
        if all(t[i]==t[i+p] for i in range(len(t)-p)): return True
    return False
def sigs(f):
    S=set()
    for seg in load(f):
        n=0
        for i in range(0,len(seg)-K+1):
            w=seg[i:i+K]
            c=canon(w)
            nl=len(set(c))
            if nl<3 or periodic(c): continue
            S.add(hash(c)); n+=1
            if n>=MAXW: break
    return S
if __name__=='__main__':
    ms=[l.split()[0] for l in open('ms.txt')]
    idx=collections.defaultdict(set); per={}
    for m in ms:
        S=sigs(os.environ.get('OUT','out')+'/%s.txt'%m); per[m]=len(S)
        for h in S: idx[h].add(m)
    pair=collections.Counter(); 
    for h,s in idx.items():
        if 2<=len(s)<=6:
            s=sorted(s)
            for i in range(len(s)):
                for j in range(i+1,len(s)): pair[(s[i],s[j])]+=1
    res=[(c,a,b,per[a],per[b]) for (a,b),c in pair.items()]
    res.sort(reverse=True)
    json.dump(res,open(sys.argv[1],'w'))
    print(sum(1 for v in per.values() if v), 'machines with sigs')
    for r in res[:60]: print(*r)

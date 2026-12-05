# detect.py MACHINE : phase-pair and fixed-point substitution search on the record snapshots of one machine
import sys, gzip, json, collections
import os
SNAPS=os.environ.get('MORPH_SNAPS','/tmp/morph/snaps')  # gzipped msnap output of candidate machines
sys.setrecursionlimit(20000)
from solve import solve
import rec
def tokens(w):  # 1^k 0 tokens as letters
    return tuple(len(p) for p in w.split('0'))
def blocks(w,b,o):
    return tuple(w[o+i*b:o+(i+1)*b] for i in range((len(w)-o)//b))
def views(w):
    yield 'tok', tokens(w)
    yield 'tokrev', tokens(w[::-1])
    yield 'b1', w
    for o in range(2): yield 'b2o%d'%o, blocks(w,2,o)
def join(x):
    if isinstance(x,str): return x
    return '|'.join(str(y) for y in x) if x and isinstance(x[0],int) else ''.join(x)
def main(m, maxpairs=4000):
    groups=collections.defaultdict(list)
    for l in gzip.open(os.path.join(SNAPS,'%s.txt.gz'%m),'rt'):
        f=l.split()
        if len(f)==5: groups[f[1]+f[2]].append((int(f[0]),f[4]))
    found=[]
    # 1. fixed point of s on the final tape (both ends)
    for g,L in groups.items():
        w=L[-1][1]
        if len(w)<200: continue
        for name,x in views(w):
            for k in (40,80):
                if len(x)<3*k: continue
                for src in (x, x[::-1]):
                    r=solve(src[:k], src, JP=6, LMX=8, prefix=True, minratio=1.3)
                    if r:
                        pl,s,_=r
                        # extend: s(src[:K]) prefix check for the largest K
                        from solve import apply
                        # longest n with P s(src[:n]) a prefix of src
                        pos=pl; n=0
                        while n<len(src):
                            w_=s.get(src[n])
                            if w_ is None or src[pos:pos+len(w_)]!=w_ or pos+len(w_)>len(src): break
                            pos+=len(w_); n+=1
                        K=n
                        if pos<0.9*len(src): continue
                        seg=src[:n] if isinstance(src,str) else join(src[:n])
                        if len(seg)>=200 and (rec.Nall(seg,8,10) or 0)<=4: continue
                        found.append(dict(kind='fixedpoint',group=g,view=name,rev=src is not x,k=k,K=K,cover=pos/len(src),P=pl,s={str(a):join(b) for a,b in s.items()}))
                        break
    # 2. phase pairs u -> v in each group
    for g,L in groups.items():
        seq=[]; last=None
        for st,w in L:
            if w!=last: seq.append((st,w)); last=w
        idx=[]; nl=60
        for i,(st,w) in enumerate(seq):
            if len(w)>=nl: idx.append(i); nl=int(len(w)*1.3)+1
        tried=0
        for i in idx:
            u=seq[i][1]
            if rec.Nall(u,8,10) is not None and rec.Nall(u,8,10)<=2: continue
            hit=False
            for j in range(i+1,len(seq)):
                v=seq[j][1]; r=len(v)/len(u)
                if r<1.2: continue
                if r>8: break
                tried+=1
                if tried>maxpairs: break
                for (nu,xu),(nv,xv) in zip(views(u),views(v)):
                    rr=solve(xu,xv,JP=4,LMX=6,budget=3000)
                    if rr:
                        pl,s,q=rr
                        found.append(dict(kind='pair',group=g,view=nu,i=i,j=j,su=seq[i][0],sv=seq[j][0],lu=len(u),lv=len(v),P=pl,Q=q,s={str(a):join(b) for a,b in s.items()}))
                        hit=True; break
                if hit: break
    return found
if __name__=='__main__':
    m=sys.argv[1]
    f=main(m)
    print(json.dumps({'m':m,'found':f}))

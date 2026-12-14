import sys, random
from multiprocessing import Pool
sys.path.insert(0,'.')
from qweight import nxt, is_dyck_prefix
import descent
K=int(sys.argv[2])
def im3(w):
    for _ in range(3):
        w=nxt(w)
        if w is None: return None
    return w
def facs(w):
    s='^'+w+'$'
    return {s[i:i+K] for i in range(len(s)-K+1)}
if __name__=="__main__":
    descent.L=int(sys.argv[1]); ws=[]; descent.gen('',0,ws)
    F=set(); n=0
    with Pool() as p:
        for v in p.imap_unordered(im3,ws,chunksize=2000):
            if v: n+=1; F|=facs(v)
    # real run words
    u='VKQ'
    for r in range(25):
        u=nxt(u)
        if r>=3: F|=facs(u)
    print("im3 words",n,"factors",len(F),flush=True)
    # transitions: from (K-1)-context to next char
    nxtc={}
    for f in F: nxtc.setdefault(f[:-1],set()).add(f[-1])
    random.seed(int(sys.argv[3])); tried=dead=0; ex=None
    for _ in range(int(sys.argv[4])):
        ctx='^'; s=''
        while True:
            ch=random.choice(sorted(nxtc.get(ctx[-(K-1):],{'$'})))  if len(ctx)>=K-1 else None
            if ch is None:
                # short context: pick factors starting with ctx
                opts=[f for f in F if f.startswith(ctx)]
                f=random.choice(opts); s=f[1:]; ctx=f
                if s.endswith('$'): s=s[:-1]; break
                continue
            if ch=='$': break
            s+=ch; ctx+=ch
            if len(s)>300: s=None; break
        if not s or not is_dyck_prefix(s): continue
        tried+=1
        if nxt(s) is None:
            dead+=1; ex=ex or s
    print("K",K,"random words in R_K:",tried,"dying:",dead,"example:",ex)

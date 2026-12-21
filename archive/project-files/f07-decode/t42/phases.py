"""Log the tape each time the head reaches the right end (phase changes), with the exact block accelerator bacc4."""
import sys, time, json, bacc4
from bacc4 import WORDS
last=[-10**18]; out=open(sys.argv[2],'a')
def tokens(L):
    toks=[]; raw=''
    for w,n in L.r:              # far left .. near
        k=WORDS.get(w) if len(w)>1 else None
        if k:
            if raw: toks.append(raw); raw=''
            toks.append(f"{k[0]}{k[1]}^{n}")
        else:
            raw+=''.join(map(str,reversed(w)))*n
    if raw: toks.append(raw)
    return toks
def edge(t,L,st):
    if t-last[0] > max(10**6, t//50):
        out.write(json.dumps({'t':t,'st':st,'tape':tokens(L)})+'\n'); out.flush()
    last[0]=t
bacc4.EDGE=edge
t0=time.time()
res=bacc4.run(int(float(sys.argv[1])))
print(res[0],res[1],round(time.time()-t0,1),'s')

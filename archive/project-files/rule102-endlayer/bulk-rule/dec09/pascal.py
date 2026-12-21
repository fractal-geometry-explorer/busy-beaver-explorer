from cl import *
import collections
seen=pickle.load(open('seen3_1M.pkl','rb'))
def letters(sea): return [1]+[] if False else [b for m,_ in sea for b in [1]+[0]*((m-1)//2)]
def pxor(z,c=0):
    out=[]
    for b in z: c^=b; out.append(c)
    return out
ROWS={}
for k in range(0,16):
    w=[1]*64
    for _ in range(k): w=pxor(w)
    ROWS[k]=w
def match(z):
    # z equals some row k (any phase p, any complement) prefix?
    n=len(z)
    for k in range(16):
        for p in range(16):
            r=ROWS[k][p:p+n]
            if r==z: return ('row',k)
            if [1-b for b in r]==z: return ('crow',k)
    return None
st=collections.Counter(); ex=collections.defaultdict(list)
for t in seen:
    body=t[:-4]; segs=[]; cur=[]; np=0
    for x in body:
        if regular(x): cur.append(x)
        else: segs.append(cur); cur=[]; np+=1
    segs.append(cur)
    for i in range(1,np):   # middle seas only
        z=letters(segs[i]); L=len(z)
        if L<4: continue
        r=match(z)
        st[('pascal' if r else 'other', min(L,12)//4*4)]+=1
        if not r and len(ex[L])<2: ex[L].append(fmt(t))
for k in sorted(st): print(k,st[k])
for L in sorted(ex)[:6]: print(L,ex[L])

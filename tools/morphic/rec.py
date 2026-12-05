import collections
def R(w,n,k=3):
    c=collections.Counter(w[i:i+n] for i in range(len(w)-n+1))
    return sum(1 for x in c.values() if x>=k)
def profile(w):
    return [R(w,n) for n in (8,16,32,64)]
def Nall(w,n,K=30):
    W=K*n
    if len(w)<2*W: return None
    s=None
    for a in range(0,len(w)-W+1,W//2):
        f={w[i:i+n] for i in range(a,a+W-n+1)}
        s=f if s is None else s&f
    return len(s)
def uprof(w):
    return [Nall(w,n) for n in (4,8,16,32)]

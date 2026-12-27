import re
TOPJ=' a 1^6 a u a 1^8 u a 1^6 a 1^8 a^2 u 1^6'
T=['a^4 u a^4','a^4 u a u 1^4','a^2 u 1^4 a^5','a^2 u 1^4 a^2 u 1^4']
S=['a^7','a^4 u 1^4','a 1^6 a^4','a 1^6 a u 1^4']
UB=re.compile(r' u(?:\^(\d+))?$')
def split(left):
    """left token string at a checkpoint -> (prefix string, digits [lowest..], blocks [lowest.. top]) or None.
    blocks[i] is the block right of marker i; blocks has len(digits)+1 entries: the last is the top block."""
    if not left.endswith(' a 1^2'): return None
    s=left[:-6]
    m=UB.search(s)
    if not m: return None
    top=int(m.group(1) or 1); s=s[:m.start()]
    for i,x in enumerate(T):
        if s.endswith(TOPJ+' '+x): td=i; s=s[:-len(TOPJ+' '+x)]; break
    else: return None
    digs=[];blocks=[]
    while True:
        m=UB.search(s)
        if not m: break
        n=int(m.group(1) or 1); s2=s[:m.start()]
        for i,x in enumerate(S):
            if s2.endswith(' '+x):
                digs.append(i);blocks.append(n); s=s2[:-len(x)-1]; break
        else: break
    digs.reverse();blocks.reverse()
    return s,digs+[td],blocks+[top]
def join(prefix,digs,blocks):
    s=prefix
    for d,n in zip(digs[:-1],blocks[:-1]):
        s+=' '+S[d]+(' u' if n==1 else f' u^{n}')
    s+=TOPJ+' '+T[digs[-1]]+f' u^{blocks[-1]}'+' a 1^2'
    return s

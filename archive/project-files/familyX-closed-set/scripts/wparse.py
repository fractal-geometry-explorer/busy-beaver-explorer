# parse a word into tokens D,o,i and widgets [110],[011],[001],[000],[010] with an optional leading 0/00; minimise widgets
TOK={'1100':'D','0110':'o','0010':'i'}
WID=['110','011','001','000','010']
def wparse(w):
    w=w.rstrip('0'); n=len(w)
    W=w+'0'*8
    INF=10**9
    best=[INF]*(n+9); ch=[None]*(n+9)
    for j in range(n,n+9): best[j]=0
    for j in range(n-1,-1,-1):
        t=W[j:j+4]
        if t in TOK and best[j+4]<best[j]: best[j]=best[j+4]; ch[j]=(TOK[t],4)
        t=W[j:j+3]
        if t in WID and best[j+3]+1<best[j]: best[j]=best[j+3]+1; ch[j]=('['+t+']',3)
    res=None
    for pre in ('','0','00'):
        if w.startswith(pre) or pre=='' :
            if not w.startswith(pre): continue
            j=len(pre)
            if best[j]<INF and (res is None or best[j]<res[0]): res=(best[j],pre,j)
    if res is None: return None
    out=['<%s>'%res[1]] if res[1] else []; j=res[2]
    while j<n:
        c,l=ch[j]; out.append(c); j+=l
    return out

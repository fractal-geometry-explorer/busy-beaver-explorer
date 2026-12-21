import re
def parse_items(s):
    """s: full left string (leading zeros allowed). items MSB-first (digits (k,u,v) and 'M'), a, b ; minimal #items"""
    s=s.lstrip('0')
    m=re.search(r'000((10)*)$',s); b=len(m.group(1))//2; core=s[:m.start()]
    n=len(core)
    tail=[False]*(n+3); tail[n]=True
    for i in range(n-2,-1,-1): tail[i]= core[i:i+2]=='10' and tail[i+2]
    best=[None]*(n+1)
    for i in range(n,-1,-1):
        cand=None
        if tail[i]: cand=(0,None,None,(n-i)//2)
        if core.startswith('001',i) and best[i+3] is not None:
            c=best[i+3][0]+1
            if cand is None or c<cand[0]: cand=(c,'M',i+3,None)
        j=i;u=0
        while True:
            for k,z in ((1,''),(0,'00')):
                if core.startswith(z,j):
                    j2=j+len(z); v=0
                    while True:
                        if j2>i and (k==0 or u or v) and best[j2] is not None:
                            c=best[j2][0]+1+(0.5 if (u==0 or v==0) else 0)
                            if cand is None or c<cand[0]: cand=(c,(k,u,v),j2,None)
                        if core.startswith('01',j2): j2+=2; v+=1
                        else: break
            if core.startswith('10',j): j+=2;u+=1
            else: break
        best[i]=cand
    if best[0] is None: return None
    items=[]; i=0
    while best[i][1] is not None:
        items.append(best[i][1]); i=best[i][2]
    return items,best[i][3],b

# token-level item parser for canon RLE tokens (huge counts OK)
def expand(L):
    out=[]  # elements: '0','1', or ('X',m) meaning (10)^m
    for w,n in L:
        if w=='10':
            if n<=4: out+=['1','0']*n
            else: out+=['1','0',('X',n-4),'1','0','1','0','1','0']
        else: out+=[w]*n
    return out
def runlen(E,i):
    """list of (j, m): positions j after consuming a (10)-run of total m starting at i (m>=0), all prefixes"""
    res=[(i,0)]; m=0; j=i
    while True:
        if j<len(E) and isinstance(E[j],tuple): m+=E[j][1]; j+=1; res.append((j,m)); continue
        if j+1<len(E) and E[j]=='1' and E[j+1]=='0': m+=1; j+=2; res.append((j,m)); continue
        break
    return res
def parse_tokens(L):
    """canon tokens of left side -> (items MSB-first, a, b) minimal items"""
    E=expand(L)
    # strip trailing: (10)^b ; 000 ; (10)^a handled by DP end condition
    n=len(E)
    # find b: trailing run
    rb=runlen_rev(E)
    jb,b=rb
    assert E[jb-3:jb]==['0','0','0'], E[jb-3:jb]
    core_end=jb-3
    best=[None]*(core_end+1)
    import functools
    INF=10**18
    for i in range(core_end,-1,-1):
        cand=None
        # a-run to end
        for j,m in runlen(E,i):
            if j==core_end: cand=(0,None,None,m)
        for j,m in runlen(E,i):
            if m>=1 and j<core_end and E[j]=='1' and best[j+1] is not None:
                c=best[j+1][0]+1.2
                if cand is None or c<cand[0]: cand=(c,('Y',m),j+1,None)
        if E[i:i+1]==['1'] and i+1<=core_end and best[i+1] is not None:
            c=best[i+1][0]+1.5
            if cand is None or c<cand[0]: cand=(c,'I',i+1,None)
        if E[i:i+3]==['0','0','1'] and i+3<=core_end and best[i+3] is not None:
            c=best[i+3][0]+1
            if cand is None or c<cand[0]: cand=(c,'M',i+3,None)
        for j,u in runlen(E,i):
            for k,z in ((1,0),(0,2)):
                if z and E[j:j+2]!=['0','0']: continue
                j2=j+z
                opts=[(j2,0)]
                if j2<len(E) and E[j2]=='0':
                    for j3,m in runlen(E,j2+1):
                        if j3<len(E) and E[j3]=='1': opts.append((j3+1,m+1))
                for j4,v in opts:
                    if j4<=i or j4>core_end or best[j4] is None: continue
                    if k==1 and u==0 and v==0: continue
                    c=best[j4][0]+1+(0.5 if (u==0 or v==0) else 0)
                    if cand is None or c<cand[0]: cand=(c,(k,u,v),j4,None)
        best[i]=cand
    # leading zeros
    i=0
    while E[i]=='0': i+=1
    if best[i] is None: return None
    items=[]
    while best[i][1] is not None:
        items.append(best[i][1]); i=best[i][2]
    return items,best[i][3],b
def runlen_rev(E):
    j=len(E); m=0
    while True:
        if j>0 and isinstance(E[j-1],tuple): m+=E[j-1][1]; j-=1; continue
        if j>1 and E[j-2]=='1' and E[j-1]=='0': m+=1; j-=2; continue
        break
    return j,m

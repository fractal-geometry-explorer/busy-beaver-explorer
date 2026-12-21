import sys,re
# print tape at record as tokens: alternating runs >= 2*MIN cells become (10)^n or (01)^n (n pairs, + leftover handled), junk literal
MIN=int(sys.argv[1]) if len(sys.argv)>1 else 6
NT=int(sys.argv[2]) if len(sys.argv)>2 else 30
for line in sys.stdin:
    t,st,h,tp=line.split()
    # find maximal alternating segments
    out=[];i=0;n=len(tp);lit=''
    segs=[];start=0
    for j in range(n-1):
        if tp[j]==tp[j+1]: segs.append((start,j+1)); start=j+1
    segs.append((start,n))
    toks=[]
    for a,b in segs:
        s=tp[a:b]
        if len(s)>=2*MIN:
            # keep first char + pairs
            w=s[0:2]; k=len(s)//2; rem=s[2*k:]
            toks.append(f"({w})^{k}"+rem)
        else: toks.append(s)
    # merge consecutive literal tokens
    res=[];buf=''
    for x in toks:
        if x.startswith('('):
            if buf: res.append(buf); buf=''
            res.append(x)
        else: buf+=x
    if buf: res.append(buf)
    print(t,st,' '.join(res[:NT]))

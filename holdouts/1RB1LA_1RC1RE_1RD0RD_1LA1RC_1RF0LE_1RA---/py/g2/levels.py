"""Parse a checkpoint tape (tokens u=101011, a=10, w=au) into the base-4 counter: prefix, levels (marker digit,
block, junk after the block) and the top marker digit and block."""
import re
S=['a^7','a^4 u 1^4','a 1^6 a^4','a 1^6 a u 1^4']
TSETS=[['a^4 u a^4','a^4 u a u 1^4','a^2 u 1^4 a^5','a^2 u 1^4 a^2 u 1^4'],   # first generation
       ['a u a^4','a u a u 1^4','a 1^6 a^5','a 1^6 a^2 u 1^4']]                # second generation
DSETS=[S]+TSETS
TAIL=' a 1^8'
MINB=4
UB=re.compile(r' u(?:\^(\d+))?$')
BIG=re.compile(r' u\^(\d+)(?= |$)')
def split(left):
    if not left.endswith(TAIL): return None
    s=left[:-len(TAIL)]
    m=UB.search(s)
    if not m or int(m.group(1) or 1)<MINB: return None
    top=int(m.group(1)); s=s[:m.start()]
    for g,T in enumerate(TSETS):
        hit=[i for i,x in enumerate(T) if s.endswith(' '+x)]
        if hit: td=hit[0]; s=s[:-len(T[td])-1]; break
    else: return None
    levels=[]
    while True:
        last=None
        for m in BIG.finditer(s):
            if int(m.group(1))>=MINB: last=m
        if last is None: break
        n=int(last.group(1)); junk=s[last.end():]; s2=s[:last.start()]
        if ' w' in junk or any(int(x)>=20 for x in re.findall(r'\^(\d+)',junk)): break
        found=None
        for g2,SS in enumerate(DSETS):
            for i,x in enumerate(SS):
                if s2.endswith(' '+x) or s2==x: found=(g2,i,x)
            if found: break
        if not found: break
        g2,i,x=found
        levels.append(((g2,i),n,junk)); s=s2[:-len(x)].rstrip(' ')
    levels.reverse()
    return s,levels,(g,td,top)
def join(prefix,levels,topt):
    g,td,top=topt; s=prefix
    for d,n,junk in levels:
        s+=(' ' if s else '')+DSETS[d[0]][d[1]]+f' u^{n}'+junk
    return s+' '+TSETS[g][td]+f' u^{top}'+TAIL
def cmax(levels,topt):
    a=0
    for d,n,j in levels: a=a*4+(3-d[1])
    return a*4+(3-topt[1])
def apply(prefix,levels,topt,c):
    """the tape c trips later (c <= cmax: no carry out of the lowest marker)"""
    dg=[d[1] for d,n,j in levels]+[topt[1]]; bl=[n for d,n,j in levels]+[topt[2]]
    m=len(dg); nd=[0]*m; nb=list(bl); low=0
    for j in range(m-1,-1,-1):
        w=4**(m-1-j); a=(low+c)//w
        d=dg[j]; full,rem=divmod(a,4); inc=2*full
        for x in range(rem):
            if (d+x)%4 in (1,3): inc+=1
        nb[j]+=inc; nd[j]=(d+a)%4
        if j==0: assert d+a<=3
        low+=d*w
    lv=[((levels[i][0][0],nd[i]),nb[i],levels[i][2]) for i in range(m-1)]
    return join(prefix,lv,(topt[0],nd[-1],nb[-1]))

# block-level single-cycle tool for table 1RB0RE_1LC---_0RA0LD_1LC1LD_1RF0LA_1RC1RE (rightward sweep state F=5)
W=[[1,0],[1,-1],[0,0],[1,1],[1,0],[1,1]]
M=[[1,1],[-1,0],[1,-1],[-1,-1],[1,-1],[1,1]]
NX=[[1,4],[2,-1],[0,3],[2,3],[5,0],[2,4]]
def tape_of(blocks,pad=40):
    t=[0]*pad
    for b in blocks:
        if isinstance(b,tuple): t+= [1,1,1,0]*b[1]
        else: t+=[1]*b+[0]
    return t+[0]*pad, pad
def blocks_of(t,start):
    out=[];k=0;i=start
    last=max(i for i,c in enumerate(t) if c) if any(t) else start
    while i<=last+1:
        if t[i]: k+=1
        else: out.append(k);k=0
        i+=1
    return out
def comp(bl):
    out=[];run=0
    for b in bl:
        if b==3: run+=1
        else:
            if run: out.append(('D',run));run=0
            out.append(b)
    if run: out.append(('D',run))
    return out
def fmt(bl):
    s=''
    for b in comp(bl):
        if isinstance(b,tuple): s+='.' if b[1]==1 else '(%d)'%b[1]
        else: s+=str(b) if b<10 else '[%d]'%b
    return s
def cycle(t,p,lim=10**7):
    """from sweep start (state F at p, cell p-1 =1 first cell of gadget, all left blank) run to next sweep start"""
    s=5;n=0;lo=p-1
    while True:
        x=t[p];nx=NX[s][x]
        if nx<0: return None,n,p
        t[p]=W[s][x];p+=M[s][x];s=nx;n+=1
        if p<1 or p>=len(t)-1: return 'edge',n,p
        lo=min(lo,p)
        if s==5 and t[p-1]==1 and not any(t[lo-1:p-1]): return t,n,p
        if n>lim: return 'lim',n,p
def run_blocks(bl,cycles,show=True,pad=200):
    t,p0=tape_of(bl,pad); p=p0+1; res=[]
    for c in range(cycles):
        r,n,p=cycle(t,p)
        if r is None: res.append(('HALT',n)); break
        if isinstance(r,str): res.append((r,n)); break
        b=blocks_of(t,p-1); res.append((fmt(b),n))
        if show: print(c+1,n,fmt(b))
    return res

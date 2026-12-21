import sys
X="1RB0RB_1RC0LE_1LD1LA_---0LC_1RF1LE_1RA0RA"; Y="1RB1LA_1LA0RC_1RD1RC_1LE0RC_---0LF_1LE0LA"
def parse(M):
    T={}
    for s,g in enumerate(M.split('_')):
        for y in range(2):
            q=g[3*y:3*y+3]
            T[(s,y)]=None if q[2]=='-' else (int(q[0]),1 if q[1]=='R' else -1,ord(q[2])-65)
    return T
TX,TY=parse(X),parse(Y)
def run(T,n):
    tape={};h=0;q=0;out=[]
    for t in range(n):
        out.append((q,h,dict(tape)) if False else None)
        s=tape.get(h,0); r=T[(q,s)]
        if r is None: break
        tape[h]=r[0]; h+=r[1]; q=r[2]
        yield q,h,tape
NY=int(sys.argv[1]); W=int(sys.argv[2]) if len(sys.argv)>2 else 3
# Y configs list
def img(tape,h):
    lo=min(list(tape)+[h]); hi=max(list(tape)+[h])
    s=[];hp=None
    for p in range(lo,hi+1):
        if p==h: hp=len(s)
        if tape.get(p,0): s+=[1,1]
        else: s+=[0]
    return s,hp
ys=[]
tape={};h=0;q=0
for t in range(NY):
    s=tape.get(h,0)
    im,hp=img(tape,h); ys.append((q,s,im,hp))
    r=TY[(q,s)]
    if r is None: break
    tape[h]=r[0];h+=r[1];q=r[2]
# X run, match greedily
from collections import Counter,defaultdict
stats=defaultdict(Counter)
xt={};xh=0;xq=0;i=0;tx=0;unm=0
def xstr():
    lo=min(list(xt)+[xh]);hi=max(list(xt)+[xh])
    return [xt.get(p,0) for p in range(lo,hi+1)], xh-lo
while i<len(ys) and tx<NY*20:
    q,s,im,hp=ys[i]
    xs,xp=xstr()
    # compare after stripping trailing zeros
    a=im[:]; b=xs[:]
    while a and a[-1]==0: a.pop()
    while b and b[-1]==0: b.pop()
    # leading zeros: Y image lo may include head padding; strip leading zeros, adjust
    la=0
    while la<len(a) and a[la]==0: la+=1
    lb=0
    while lb<len(b) and b[lb]==0: lb+=1
    L=max(len(a)-la+0,0)
    ok=False
    if (len(a)-la)==(len(b)-lb) or True:
        A=a[la:];B=b[lb:]
        n=max(len(A),len(B));A+= [0]*(n-len(A));B+=[0]*(n-len(B))
        # offset of head image in stripped coords
        hy=hp-la; hx=xp-lb
        d=[k for k in range(n) if A[k]!=B[k]]
        if all(abs(k-hy)<=W for k in d) and abs(hx-hy)<=W:
            loc=tuple(B[k] if 0<=k<n else 0 for k in range(hy-W,hy+W+2))
            ref=tuple(A[k] if 0<=k<n else 0 for k in range(hy-W,hy+W+2))
            stats[(q,s)][(xq,hx-hy,ref,loc)]+=1
            i+=1; continue
    # advance X
    sx=xt.get(xh,0); r=TX[(xq,sx)]
    if r is None: print("X halt"); break
    xt[xh]=r[0];xh+=r[1];xq=r[2];tx+=1
print("matched Y steps",i,"X steps",tx)
for k in sorted(stats):
    print("Y",chr(65+k[0]),k[1])
    for v,c in stats[k].most_common(6): print("   X%s off%d ref%s x%s : %d"%(chr(65+v[0]),v[1],''.join(map(str,v[2])),''.join(map(str,v[3])),c))

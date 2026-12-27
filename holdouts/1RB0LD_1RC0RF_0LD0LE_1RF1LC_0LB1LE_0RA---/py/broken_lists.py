"""Lists of 1RB0LD_1RC0RF_0LD0LE_1RF1LC_0LB1LE_0RA--- after the pattern breaks (README, "After an even width").

A list is words ws and blocks bs: ws[0] bs[0] ws[1] bs[1] ... (blocks of 010, the last one growing).  Where the digits
are standard the base-4 jumps of lean/Cycle.lean are used; every other trip is run on the machine (c/trip_lib.c) with
long blocks cut to a short stand-in of the same remainder mod 6, and the blocks of the result matched back.

usage: broken_lists.py check SEED COUNT   random lists against the plain machine, visit by visit
"""
import ctypes,os,re,subprocess,sys
HERE=os.path.dirname(os.path.abspath(__file__))
SO=os.path.join(os.environ.get("TMPDIR","/tmp"),"bb18251_trip.so")
if not os.path.exists(SO):
    subprocess.check_call(["gcc","-O2","-shared","-fPIC","-o",SO,os.path.join(HERE,"..","c","trip_lib.c")])
lib=ctypes.CDLL(SO);lib.trip.argtypes=[ctypes.c_char_p,ctypes.c_int,ctypes.c_int,ctypes.c_longlong]
F={(0,0):7,(0,1):5,(1,0):5,(1,1):3,(2,0):4,(2,1):2,(3,0):2,(3,1):0}
H=[1,2,4,5]
STD=re.compile(r'(011)?((?:1010)*)([01])$')
class Halt(Exception):pass
class Odd(Exception):pass
cache={}
def digit(w):
    if w in cache:return cache[w]
    m=STD.match(w); r=None if not m else (2 if m.group(1) else 0)+(m.group(3)=='0')
    cache[w]=r;return r
MIN=3; BIG=10
RUN=re.compile(r'(?:010){3,}')
def sur(b): return b if b<=BIG+9 else BIG+4+(b-BIG-4)%6   # 14..19 keep mod 6
def tokens(c):
    """string -> words, blocks; the final run of 010 is always the last block"""
    m=re.search(r'(?:010)*$',c); x=len(m.group())//3; body=c[:m.start()]
    ws=[];bs=[];pos=0
    for m in RUN.finditer(body):
        ws.append(body[pos:m.start()]);bs.append(len(m.group())//3);pos=m.end()
    ws.append(body[pos:]);bs.append(x)
    return ws,bs
def rawtrip(ws,bs):
    ss=[sur(b) for b in bs]
    c=''.join(w+'010'*s for w,s in zip(ws,ss))
    n=len(c);size=n+240
    buf=ctypes.create_string_buffer(bytes(120)+bytes(48*0+int(z) for z in c)+bytes(120),size)
    p=lib.trip(buf,size,120+n,2000*n+200000)
    if p==-1: raise Halt
    if p<0: raise Odd('trip %d'%p)
    r=''.join('1' if z else '0' for z in buf.raw[:p]).lstrip('0')
    # a leading 0 of a block '010' at the left end was stripped: restore if it helps
    if r.startswith('10010') or r=='10': r='0'+r
    w2,b2=tokens(r)
    if ss==bs: return w2,b2
    return w2,align(bs,ss,b2)
def align(bs,ss,b2):
    """images of the old blocks in order: a new block is one old block (+-4), or 2-3 joined ones, or made of small stuff.
    fast path: equal beginnings; the rest by dynamic programming"""
    out=[];k=0;n=len(ss);m=len(b2)
    while k<n and k<m and abs(b2[k]-ss[k])<=3 and ss[k]>7 and (k+1>=n or k+1>=m or abs(b2[k+1]-ss[k+1])<=3): out.append(b2[k]+bs[k]-ss[k]);k+=1
    A=ss[k:];Bn=b2[k:];off=[b-t for b,t in zip(bs[k:],A)]
    INF=10**9;na=len(A);nb=len(Bn)
    best=[[INF]*(nb+1) for _ in range(na+1)];how=[[None]*(nb+1) for _ in range(na+1)];best[na][nb]=0
    for x in range(na,-1,-1):
        for y in range(nb,-1,-1):
            if x==na and y==nb: continue
            c=INF;h=None
            if x<na and A[x]<8 and best[x+1][y]+A[x]<c: c=best[x+1][y]+A[x];h=(1,0)      # a small block vanishes
            if y<nb and Bn[y]<8 and best[x][y+1]+Bn[y]<c: c=best[x][y+1]+Bn[y];h=(0,1)     # a small block is made
            if y<nb:
                t=0
                for g in range(1,4):
                    if x+g>na: break
                    t+=A[x+g-1]
                    d=abs(Bn[y]-t-3*(g-1))+(g-1)
                    if d<=4*g and best[x+g][y+1]+d<c: c=best[x+g][y+1]+d;h=(g,1)
            best[x][y]=c;how[x][y]=h
    if best[0][0]>=INF: raise Odd('align %s -> %s'%(ss,b2))
    x=y=0
    while x<na or y<nb:
        g,t=how[x][y]
        if t: out.append(Bn[y]+(sum(off[x:x+g]) if g else 0))
        elif any(off[x:x+g]): raise Odd('lost')
        x+=g;y+=t
    return out
def jump(ws,bs):
    n=len(ws);s=n
    while s>0 and digit(ws[s-1]) is not None and s-1>0: s-=1
    # digits s..n-1 standard (word 0 is the prefix and is never used); keep digit s fixed
    k=n-s
    if k<2: return ws,bs,0
    D=[digit(w) for w in ws[s:]]; B=bs[s:]
    val=[];a=0
    for d in D: a=4*a+d; val.append(a)
    goal=(D[0]+1)*4**(k-1)-1
    for i in range(k-1):
        # block right of digit i; digit i+1 on its right
        room=(B[i]-F[D[i],D[i+1]//2]-BIG)//6
        if i==0:
            if B[0]-6<BIG: # digit 1 may step only if there is room
                if D[1]<=1: goal=min(goal,(val[0]*4+1+1)*4**(k-2)-1)
            continue
        goal=min(goal,(4*(val[i-1]+max(room,0))+4)*4**(k-1-i)-1)
        if room<0:
            # nothing may drain here: stop before digit i+1 steps 1->2, or digit i+1 cycles
            if D[i+1]<=1: goal=min(goal,(val[i]*4+2)*4**(k-2-i)-1)
            else: goal=min(goal,(val[i]*4+4)*4**(k-2-i)-1)
    if goal<=val[-1]: return ws,bs,0
    new=[goal>>(2*(k-1-i))&3 for i in range(k)]
    W=list(ws);C=list(bs)
    for i in range(k):
        d=D[i];cyc=(goal>>(2*(k-i)))-(val[i-1] if i else 0)
        if i<k-1: C[s+i]=B[i]+F[new[i],new[i+1]//2]-F[d,D[i+1]//2]-6*cyc
        else: C[s+i]=B[i]+H[new[i]]-H[d]+6*cyc
        assert C[s+i]>=0,('neg',i,B[i],C[s+i])
        w=ws[s+i]
        if new[i]!=d:
            core=w[3:-1] if d>1 else w[:-1]
            W[s+i]=('011' if new[i]>1 else '')+core+('0' if new[i]&1 else '1')
    return W,C,goal-val[-1]
def advance(ws,bs):
    W,C,n=jump(ws,bs)
    if n: return W,C,n
    W,C=rawtrip(ws,bs); return W,C,1
def fromlist(S):
    p,n,D=S
    dg=lambda d,e:('011' if d>1 else '')+'10'*(2*e)+str(1-d%2)
    ws=['1'*p];bs=[n]
    for d,e,b in D: ws.append(dg(d,e));bs.append(b)
    return ws,bs
def text(ws,bs): return ''.join(w+'010'*b for w,b in zip(ws,bs))
if __name__=='__main__':
    import random
    sys.path.insert(0,HERE)
    import list_model as a
    rnd=random.Random(int(sys.argv[2])); cnt=0;hal=0
    for it in range(int(sys.argv[3])):
        k=rnd.randint(1,3)
        D=[[rnd.randint(0,3),rnd.choice([0,0,1,2]),rnd.randint(3,40)] for _ in range(k)]
        S=(1,rnd.randint(3,30),D); ws,bs=fromlist(S); t=a.tape(S);v=0
        try:
            while v<250:
                ws,bs,n=advance(ws,bs);v+=n
                if v>1500: break
                for _ in range(n):
                    r=a.machine(t); t=[int(z) for z in r]
                assert text(ws,bs).lstrip('0')==r.lstrip('0'),(S,v)
                cnt+=1
        except Halt:
            assert a.machine(t) is None; hal+=1
    print(cnt,'steps agree with the machine;',hal,'lists halt on both')

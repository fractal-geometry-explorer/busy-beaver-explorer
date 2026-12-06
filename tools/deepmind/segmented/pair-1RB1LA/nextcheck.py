"""Run the shared map `next` and check every state against both machines run cell by cell."""
import sys
def incB(u):
    u=list(u)
    if not u: return [True]
    if not u[0]: return [True]+u[1:]
    return [False]+incB(u[1:])
def iterInc(n,u):
    for _ in range(n): u=incB(u)
    return u
def rem(u):
    r=0
    for b in reversed(u): r = 2*r + (0 if b else 1)
    return r
def splitT(z):
    for i,b in enumerate(z):
        if b: return (i, z[i+1:])
    return (0, [])   # matches the Lean def only up to the (unused) no-true case
def toM0(w): return ('m0', incB(w), [True])
def nOnes(K,w2,s):
    if K%2==0:
        wn=[True]*(3*(K//2))+[False]+w2
        return ('m2',wn,s) if True in s else toM0(wn)
    wn=[False]*(3*(K//2)+2)+[True]+w2
    return ('m1',wn,s) if True in s else toM0(wn)
def nOneT(w0,s): return ('m2',[False]+w0,s) if True in s else toM0([False]+w0)
def nOneF(k0,w0,s): return nOnes(k0+1, iterInc(2**(k0+2)-2,w0), s)
def nMode1(w,z):
    k,s=splitT(z); return nOnes(k, iterInc(2**(k+1)-1,w), s)
def nMode2(w,z):
    k,s=splitT(z); wi=iterInc(2**(k+1)-1,w); z1=incB(s+[False])
    if k%2==0:
        w0=[False]*(3*(k//2)+1)+[True]+wi; k1,s1=splitT(z1)
        return nOneT(w0,s1) if k1==0 else nOneF(k1-1,w0,s1)
    return ('m0',[False]*(3*(k//2+1))+[True]+wi, z1)
def nMode0(w,z):
    L=len(w); u=z+[False]*(L-len(z))+[False]; z1=iterInc(rem(w)+1,u); k1,s1=splitT(z1)
    if k1==0: return nOneT([False]*L,s1)
    if not s1: return None
    return nOneF(k1-1,[False]*L,s1)
def nxt(st):
    m,w,z=st
    return {'m0':nMode0,'m1':nMode1,'m2':nMode2}[m](w,z)
def valid(st):
    m,w,z=st; return True in z and len(w)>=len(z)+1 and rem(w)>=2**len(z)
# tape encoding: Conf w r = ([0] +> data w) {B}> r ; data [] = [1,1]; data (b::u) = [1,bit b] ++ data u
def enc(st):
    m,w,z=st
    left=[0]
    for b in w: left += [1, 1 if b else 0]
    left += [1,1]
    right={'m0':[], 'm1':[0], 'm2':[0,0]}[m]
    for b in z: right += [1,0,0] if b else [0,0,0]
    return left,right   # left[0] is the cell next to the head
W=[[1,1],[1,1],[1,0],[1,0],[1,0],[0,None]]; D=[[1,-1],[-1,1],[-1,-1],[1,1],[1,1],[1,0]]; N=[[1,0],[2,3],[0,2],[4,1],[1,5],[1,None]]
def machine(var):
    w=[r[:] for r in W]; n=[r[:] for r in N]
    if var=='B': w[5][0]=1; n[5][0]=2
    return w,D,n
def key(tape,p,q):
    cells={i:v for i,v in tape.items() if v}
    if not cells: return (q,())
    lo=min(min(cells),p); hi=max(max(cells),p)
    return (q, p-lo, tuple(tape.get(i,0) for i in range(lo,hi+1)))
def cfgkey(st):
    l,r=enc(st); t={}
    for i,v in enumerate(l): t[-1-i]=v
    for i,v in enumerate(r): t[i]=v
    return key(t,0,1)
def run(var, nmacro):
    Wm,Dm,Nm=machine(var)
    st=('m0',[False,False],[True]); target=cfgkey(st)
    tape={}; p=0; q=0; steps=0; visits=0
    while True:
        if key(tape,p,q)==target:
            visits+=1
            if visits>nmacro: return 'ok', steps
            st2=nxt(st)
            if st2 is None: halted='expect_halt'; target=None
            else:
                assert valid(st2), st2; st=st2; target=cfgkey(st)
        s=tape.get(p,0)
        if Nm[q][s] is None:
            return ('halt', steps, visits)
        tape[p]=Wm[q][s]; p+=Dm[q][s]; q=Nm[q][s]; steps+=1
        if steps>int(sys.argv[2]): return ('budget', steps, visits, st[0], len(st[1]), len(st[2]))
for var in 'AB':
    print(var, run(var, int(sys.argv[1])))

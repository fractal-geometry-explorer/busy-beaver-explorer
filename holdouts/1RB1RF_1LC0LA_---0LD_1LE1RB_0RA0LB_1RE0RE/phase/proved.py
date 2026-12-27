"""The phase rule exactly as proved in lean/PhaseTok.lean (go, res, phase_stop, phase_tail), on engine states.
   python3 proved.py before n [after ...]    states as for check_end.py
The end of the list (from the last long block on) is run by the token rules, as `EndRun` asks."""
import os,sys,time
sys.dont_write_bytecode=True
from macro import M
from check_end import Parts,load
# modes: ('D',0), ('H',0), ('H',1)
def enter(s,n): return (s,0) if n%2 else ((('H',0),0) if s[0]=='D' else (('D',0),s[1]))
def bonus(s,n): return n//2 if n%2 else (n//2-1 if s[0]=='D' else n//2)
def takes(s,k): return k if s[0]=='D' else (k+s[1])//2
def gains(s,k): return 2*k if s[0]=='D' else 3*((k+s[1])//2)
def leaves(s,k): return s if s[0]=='D' else ('H',(k+s[1])%2)
def outB(s,n,g):
    if enter(s,n)[0][0]=='D': return 4*g+n+(5 if s[0]=='D' else 6 if s[1]==0 else 10)
    return 6*g+n+(7 if s[0]=='D' else 8)
def outK(s,n,k,g):
    e,x=enter(s,n)
    return k-g-1-x if e[0]=='D' else k+e[1]-2*g-2
def head(m,k):
    q,r=divmod(k,3)
    return (('D',0),m+4*q) if r==0 else (('H',r-1),m+4*q+1)
def head2(m,k): return (('H',k),m) if k<2 else head(m+3,k-2)
def go(k,l):
    s,g=head(2,k);gs=[g]                              # last = nearest
    for i,(n,k) in enumerate(l):
        assert n>=1 and k>=2
        t,x=enter(s,n);g=gs[-1]
        if takes(t,k)<=g+x: gs[-1]=g+x-takes(t,k);gs.append(gains(t,k)+bonus(s,n));s=leaves(t,k)
        elif len(gs)==1:
            N=outB(s,n,g);K=outK(s,n,k,g);s,g=head(N//2,K) if N%2 else head2(N//2-1,K);gs=[g]
        else:
            gs.pop();assert gs[-1]>0;gs[-1]-=1
            return 'stop',gs,[(outB(s,n,g),outK(s,n,k,g))]+l[i+1:]
    return 'tail',gs,s
W={'A':[1,0,2],'B':[1,0],'x':[1],'z':[0],'t':[2]}
def endrun(s,X,G=1<<200):
    """tokens from <B, out s X, 1 1 U^G>: returns (c, Y); or 'HALT'"""
    m=M(L=[],R=[['U',G],1,1],mode='B')
    for c,n in reversed(X): m.pushw(c,n)
    if s==('H',1): m.pushw('A',1)
    if s[0]=='H': m.L+=[1,0]
    for i in range(10**9):
        m.normL();m.normR()
        R=m.R;L=m.L
        assert len(R)>=1 and type(R[0]) is list and R[0][1]>G//2
        if m.mode=='R' and len(R)==2 and R[1]==1 and L[-1]==0 and len(L)>1:
            q=m.lt(1)
            if q==2:                                    # <R, 0 2 Y, 1 U^(G-c)>
                c=G-R[0][1];L.pop();L.pop();L.append(0);return c,m.words()
        assert not(len(R)==5 and R[1:]==[1,1,0,1] and m.mode=='R'),'a jump for the first block, not valid here'
        if m.fast(): continue
        e=m.step()
        if e: return 'HALT' if e==1 else 'STUCK'
def phase(k,l,X):
    kind,gs,z=go(k,l)
    if kind=='tail':
        r=endrun(z,X)
        if type(r) is str: return r
        c,X=r;assert c+1<=gs[-1];gs[-1]-=c;l=[]
    else: l=z
    assert gs[-1]>=1 and min(gs[:-1],default=2)>=2
    ks=[g-2 for g in gs[:-1]]+[gs[-1]-1]
    return ks[0],[(5,k) for k in ks[1:]]+l,X
def split(w,big=1<<40):
    """k, blocks, end: blocks up to the last number above `big`"""
    last=max(i for i,q in enumerate(w) if q[0]=='A' and q[1]>big);l=[];i=0
    k=w[0][1];i=1
    while i<last:
        assert w[i][0]=='B' and w[i+1]==['x',1] and w[i+2][0]=='A';l.append((w[i][1],w[i+2][1]));i+=3
    assert i==last+1
    return k,l,w[i:]
def join(k,l,X):
    w=[['A',k]]
    for n,q in l: w+=[['B',n],['x',1],['A',q]]
    for c,n in X:                                        # neighbouring runs of one letter are one run
        if w[-1][0]==c: w[-1]=[c,w[-1][1]+n]
        else: w.append([c,n])
    return w
def number(a): return Parts(a).u64(2)[1] if os.path.exists(a+'.000') else int(open(a).readline().split()[0])
def same(a,w):
    """compare with a saved state one number at a time"""
    if not os.path.exists(a+'.000'): return load(a)[1]==w
    f=Parts(a);h=f.u64(8);j=0
    for i in range(h[2]):
        n,lo,hi,wide=f.u64(4)
        if w[j]!=['A',int.from_bytes(f.get(8*n),'little')]: return False
        q=lo|hi<<64
        if wide: q=int.from_bytes(f.get(8*(wide-1)),'little')
        j+=1
        if i<h[2]-1:
            if w[j:j+2]!=[['B',q],['x',1]]: return False
            j+=2
    for i in range(h[3]):
        c,lo,hi=f.u64(3)
        if w[j]!=[chr(c),lo|hi<<64]: return False
        j+=1
    return j==len(w)
if __name__=='__main__':
    p,w=load(sys.argv[1]);n=int(sys.argv[2]);after=sys.argv[3:];t=time.time()
    for i in range(n):
        k,l,X=split(w);w=None;r=phase(k,l,X);k=l=None      # one copy of the long numbers at a time
        if type(r) is str: print(r,'in the phase after phase',p+i,f'{time.time()-t:.0f} s');break
        w=join(*r);r=None
        for a in after:
            if number(a)==p+i+1: print('phase',p+i+1,f'same list as {a}:',same(a,w),f'{time.time()-t:.0f} s',flush=True)

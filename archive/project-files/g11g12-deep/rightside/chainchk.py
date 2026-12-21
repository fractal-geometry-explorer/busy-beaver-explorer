"""chainchk: independent check of the right side as a chain of one-cell transducers fed with B^N.
Cell k (k = 0 .. K-1 from cell e) holds one bit.  An excursion entering cell k in state q runs on that cell; when
the head moves right it sends a state to cell k+1 and gets back rho[k+1][state] (the passive assumption), and the
excursion ends when the head moves left.  Each cell turns its input rope into an output rope for the next cell.
rho is learned by plain simulation of the initial contents (a guess) and checked whenever cell k+1 processes the
excursion: a mismatch is reported.  Ropes are hash-consed: ('s',q) | ('c',a,b) | ('p',a,n) with lengths.
usage: python3 chainchk.py STATE e LASTCELL N   (N: number of B excursions, may be huge, e.g. 2**1320)
"""
import sys, threading
W=[[1,1],[1,1],[1,0],[1,0],[0,1],[0,0]]; MV=[[1,-1],[-1,1],[-1,-1],[-1,1],[1,1],[0,1]]; NQ=[[1,2],[0,3],[0,0],[3,4],[5,1],[-1,2]]
R=[]; RI={}; LEN=[]
def mk(t):
    i=RI.get(t)
    if i is None:
        i=len(R); R.append(t); RI[t]=i
        LEN.append(1 if t[0]=='s' else (LEN[t[1]]+LEN[t[2]] if t[0]=='c' else LEN[t[1]]*t[2]) if t[0]!='e' else 0)
    return i
EMPTY=mk(('e',))
def sym(q): return mk(('s',q))
def cat(a,b):
    if a==EMPTY: return b
    if b==EMPTY: return a
    return mk(('c',a,b))
def pw(a,n):
    if n==0 or a==EMPTY: return EMPTY
    if n==1: return a
    t=R[a]
    if t[0]=='p': return pw(t[1], t[2]*n)
    return mk(('p',a,n))
class Mismatch(Exception): pass
def main():
    f=sys.argv[1]; e=int(sys.argv[2]); last=int(sys.argv[3]); N=eval(sys.argv[4])
    T=set()
    for l in open(f):
        if l.startswith('tape '): T=set(map(int,l.split()[2:]))
    K=last-e+1
    bits=[1 if e+k in T else 0 for k in range(max(T)-e+40)]
    # rho[k][q]: response of cells k.. entered in q, by plain simulation of the initial contents (None: halts / far)
    def plain(k,q):
        tape={}; h=k; s=0
        while h>=k:
            b=tape.get(h, bits[h] if h<len(bits) else 0); nq=NQ[q][b]
            if nq<0: return 'H'
            tape[h]=W[q][b]; h+=MV[q][b]; q=nq; s+=1
            if s>10**6: return None
        return q
    rho={}
    def getrho(k,q):
        if (k,q) not in rho: rho[(k,q)]=plain(k,q)
        return rho[(k,q)]
    mism=[0]
    def excursion(k,bit,q):
        out=[]
        while True:
            nq=NQ[q][bit]
            if nq<0: raise Exception('halt on cell %d (cell %d) in %s' % (k, e+k, 'ABCDEF'[q]))
            d=MV[q][bit]; bit=W[q][bit]; q=nq
            if d<0: return bit,q,out
            out.append(q); r=getrho(k+1,q)
            if r=='H' or r is None: raise Exception('response unknown at cell %d for %s: %s' % (k+1,'ABCDEF'[q],r))
            q=r
    cur=pw(sym(1),N)
    expect_ret=0   # cell 0 must return A
    for k in range(K):
        memo={}
        def proc(node,bit):
            key=(node,bit); v=memo.get(key)
            if v is not None: return v
            t=R[node]
            if t[0]=='e': v=(bit,EMPTY,None)
            elif t[0]=='s':
                b2,qr,out=excursion(k,bit,t[1])
                o=EMPTY
                for s in out: o=cat(o,sym(s))
                v=(b2,o,qr)
            elif t[0]=='c':
                b1,o1,r1=proc(t[1],bit); b2,o2,r2=proc(t[2],b1); v=(b2,cat(o1,o2),(r1,r2))
            else:
                a,n=t[1],t[2]
                b1,o1,_=proc(a,bit); b2,o2,_=proc(a,b1)
                if b2==bit:   # period 2 (or 1): (a a)^(n//2) a^(n%2)
                    o=pw(cat(o1,o2),n//2)
                    if n%2: o=cat(o,o1); bend=b1
                    else: bend=bit
                    v=(bend,o,None)
                else:   # b1 != bit, b2 == b1 : after one a the cell is fixed at b1
                    b3,o3,_=proc(a,b1); assert b3==b1
                    v=(b1,cat(o1,pw(o3,n-1)),None)
            memo[key]=v; return v
        # returns are checked: every excursion of cell k must return rho[k][entry]; check per distinct entry state
        b,out,_=proc(cur,bits[k])
        # verify responses assumed by cell k-1: check that for every entry state seen, the excursion returned rho
        for key,(bb,oo,rr) in list(memo.items()):
            t=R[key[0]]
            if t[0]=='s' and k>0:
                ass=getrho(k,t[1])
                if rr!=ass: mism[0]+=1; print('MISMATCH cell %d entry %s from bit %d: returned %s, assumed %s' % (k, 'ABCDEF'[t[1]], key[1], 'ABCDEF'[rr], ass)); return
        if k%100==0 or LEN[out]==0:
            print('cell %d (%d): input length %d (~2^%d), output length %d, ropes %d' % (k, e+k, LEN[cur], LEN[cur].bit_length(), LEN[out], len(R)))
        if LEN[out]==0:
            print('nothing passes cell %d (%d)' % (k, e+k)); return
        cur=out
    print('input reaching cell %d: %d symbols, first %s' % (last+1, LEN[cur], R[cur] if R[cur][0]=='s' else '...'))
sys.setrecursionlimit(10**6); threading.stack_size(1<<29)
th=threading.Thread(target=main); th.start(); th.join()

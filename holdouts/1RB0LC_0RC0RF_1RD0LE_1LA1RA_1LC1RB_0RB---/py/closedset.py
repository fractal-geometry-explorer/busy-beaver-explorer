"""A search for a closed set of tapes, in words and counted blocks (negative result for this machine, see README).

usage: python3 closedset.py MACHINE K M P LMAX CAP [START [SHOW]]

An abstract tape is a sequence of cells and blocks `(w)^n`, between two blank ends.  A block is made when K copies of
a word of at most LMAX cells stand side by side (8 copies for a single cell).  Its count is kept exactly below M;
from M on only its residue mod P is kept (`>=M:r`).  One machine step on an abstract tape gives one or more abstract
tapes that together cover every tape the first one stands for (a block next to the head is unrolled; from `>=M:r` the
rest is again `>=M:r-1` or exactly M-1).  The search runs breadth first from blank tape.

  CLOSED n   n abstract tapes are closed under the step and none halts: the machine never halts
  HALT n     a halting abstract tape was reached: this abstraction is too coarse (or the machine halts)
  CAP n      CAP abstract tapes reached, no answer

    python3 py/closedset.py 1RB1LA_1LA1RB 3 6 1 4 20000                                   # CLOSED 97 (a bouncer)
    python3 py/closedset.py 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- 3 6 1 4 300000      # HALT
    python3 py/closedset.py 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB--- 3 4 2 4 300000      # CAP
"""
import sys, collections
def parse(text):
    t=[]
    for g in text.split('_'):
        row=[]
        for b in (0,1):
            x=g[3*b:3*b+3]
            row.append(None if x=='---' else (int(x[0]),1 if x[1]=='R' else -1,'ABCDEF'.index(x[2])))
        t.append(row)
    return t
Z='z'
class S:
    def __init__(s,K,M,P,LMAX): s.K,s.M,s.P,s.LMAX=K,M,P,LMAX
    def add(s,c,d):
        """count c plus count d (d int or count)"""
        if isinstance(c,int) and isinstance(d,int):
            n=c+d
            return n if n<s.M else ('g',n%s.P)
        rc=c[1] if not isinstance(c,int) else c%s.P
        rd=d[1] if not isinstance(d,int) else d%s.P
        return ('g',(rc+rd)%s.P)
    def dec(s,c):
        """counts after removing one copy (list)"""
        if isinstance(c,int): return [c-1]
        out=[('g',(c[1]-1)%s.P)]
        if (s.M-1)%s.P==(c[1]-1)%s.P: out.append(s.M-1)
        return out
    def blk(s,w,c):
        """token list for word w with count c (expand small exact counts)"""
        if isinstance(c,int) and c<(s.K if len(w)>1 else 8): return list(w)*c
        return [('r',tuple(w),c)]
    def canon(s,seq,left):
        seq=list(seq); K=s.K
        changed=True
        while changed:
            changed=False
            if left:
                while len(seq)>1 and seq[0]==Z and (seq[1]==0 or (isinstance(seq[1],tuple) and seq[1][1]==(0,))): del seq[1]; changed=True
            else:
                while len(seq)>1 and seq[-1]==Z and (seq[-2]==0 or (isinstance(seq[-2],tuple) and seq[-2][1]==(0,))): del seq[-2]; changed=True
            i=0
            while i<len(seq):
                t=seq[i]
                if isinstance(t,tuple):
                    w=list(t[1]); n=len(w)
                    if seq[i+1:i+1+n]==w: del seq[i+1:i+1+n]; seq[i]=('r',t[1],s.add(t[2],1)); changed=True; continue
                    if i>=n and seq[i-n:i]==w: del seq[i-n:i]; i-=n; seq[i]=('r',t[1],s.add(t[2],1)); changed=True; continue
                    if i+1<len(seq) and isinstance(seq[i+1],tuple) and seq[i+1][1]==t[1]: seq[i]=('r',t[1],s.add(t[2],seq[i+1][2])); del seq[i+1]; changed=True; continue
                    if i>=1 and seq[i-1]==w[-1] and n>1:
                        x=seq[i-1]; seq[i-1]=('r',tuple([x]+w[:-1]),t[2]); seq[i]=x; changed=True; i-=1; continue
                i+=1
            done=False
            for L in range(1,s.LMAX+1):
                K=s.K if L>1 else 8
                for i in range(0,len(seq)-K*L+1):
                    w=seq[i:i+L]
                    if Z in w or any(isinstance(x,tuple) for x in w): continue
                    if all(seq[i+j*L:i+(j+1)*L]==w for j in range(1,K)):
                        if any(L%d==0 and w==w[:d]*(L//d) for d in range(1,L)): continue
                        seq[i:i+K*L]=[('r',tuple(w),K if K<s.M else ('g',K%s.P))]; changed=True; done=True; break
                if done: break
        return tuple(seq)
    def expose_right(s,r):
        t=r[0]
        if t==Z: yield (0,)+r; return
        if isinstance(t,tuple):
            for c in s.dec(t[2]):
                yield from s.expose_right(t[1]+tuple(s.blk(t[1],c))+r[1:])
            return
        yield r
    def expose_left(s,l):
        t=l[-1]
        if t==Z: yield l+(0,); return
        if isinstance(t,tuple):
            for c in s.dec(t[2]):
                yield from s.expose_left(l[:-1]+tuple(s.blk(t[1],c))+t[1])
            return
        yield l
    def search(s,text,cap,start=0):
        tab=parse(text)
        init=((Z,),start,(Z,))
        seen={init}; q=collections.deque([init]); parent={init:None}
        while q:
            c=q.popleft(); l,st,r=c
            for r2 in s.expose_right(r):
                tr=tab[st][r2[0]]
                if tr is None: return 'HALT',len(seen),c,parent
                w,d,s2=tr
                if d==1: outs=[(l+(w,),s2,r2[1:])]
                else: outs=[(l2[:-1],s2,(l2[-1],w)+r2[1:]) for l2 in s.expose_left(l)]
                for (a,b,cc) in outs:
                    n=(s.canon(a,True),b,s.canon(cc,False))
                    if n not in seen:
                        seen.add(n); parent[n]=c; q.append(n)
                        if len(seen)>=cap: return 'CAP',len(seen),n,parent
        return 'CLOSED',len(seen),None,parent
def show(c):
    def cnt(x): return str(x) if isinstance(x,int) else '>=M:%d'%x[1]
    def f(seq): return ' '.join('0^inf' if t==Z else (str(t) if not isinstance(t,tuple) else '('+''.join(map(str,t[1]))+')^'+cnt(t[2])) for t in seq)
    l,s,r=c; return f(l)+' '+'ABCDEF'[s]+'> '+f(r)
if __name__=='__main__':
    text=sys.argv[1]; K,M,P,LMAX,cap=map(int,sys.argv[2:7]); start='ABCDEF'.index(sys.argv[7]) if len(sys.argv)>7 else 0
    res,n,c,parent=S(K,M,P,LMAX).search(text,cap,start)
    print(res,n,flush=True)
    if c:
        path=[]; x=c
        while x is not None: path.append(x); x=parent[x]
        print('path length',len(path))
        for x in path[:int(sys.argv[8]) if len(sys.argv)>8 else 14][::-1]: print('  ',show(x)[:300])

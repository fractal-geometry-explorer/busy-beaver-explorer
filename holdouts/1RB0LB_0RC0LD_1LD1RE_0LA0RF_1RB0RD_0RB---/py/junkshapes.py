# junkshapes.py: the junk shapes at the word end (lean/JunkShapes.lean), by direct simulation of the word pass
# (count form of `visc`, lean/Word.lean).  A tail of the round before is its tokens after its last doubler token D
# (A = 000, B = 100), then the cell where it stopped (1).  For each tail and each count n that the next round brings
# to the block reading D, report whether that round stops on the 0 just before the 1 (junk) and whether a third
# round can then meet 111 (dangerous).
# usage: python3 py/junkshapes.py MAXLEN
import itertools, sys
TOK={'A':[0,0,0],'B':[1,0,0],'D':[1,0,1,0]}
def pas(t,pos,n,out=None):
    """n visits entering at pos; returns ('stop',pos) | ('111',pos); records written blocks in out"""
    while True:
        w=t[pos:pos+5]
        if w[0]==0:
            t[pos]=1; n-=1
            if n==0: return ('stop',pos)
            continue
        if w[2]==0 and not (w[1]==1 and w[2]==1):   # 100 / 110
            b=1 if n%2==0 else 0
            if out is not None: out.append((pos,'B' if b else 'A',n))
            t[pos]=b; t[pos+1]=0; n=(n+1)//2; pos+=3; continue
        if w[1]==0 and w[3]==0:   # 1010
            if out is not None: out.append((pos,'D',n))
            n*=2; pos+=4; continue
        if w[1]==0:   # 1011 -> 0001
            t[pos]=0;t[pos+2]=0;t[pos+3]=1; continue
        return ('111',pos)
LS={'0':[0],'10':[1,0],'00':[0,0]}
def tape(l,toks,pad=40):
    t=list(LS[l])
    for x in toks: t+=TOK[x]
    P=len(t); t+= [1]+[0]*pad
    return t,P
def junkset(l,toks,nmax):
    J=[]
    for n in range(1,nmax+1):
        t,P=tape(l,toks); q=pas(t,0,n)
        if q==('stop',P-1): J.append((n,t))
    return J
def danger(t,nmax):
    for l2 in ('0','10','00'):
        for n2 in range(1,nmax+1):
            q=pas(list(LS[l2])+t[:],0,n2)
            if q[0]=='111': return (l2,n2)
    return None
if __name__=='__main__':
    L=int(sys.argv[1]) if len(sys.argv)>1 else 4
    for k in range(0,L+1):
      for w in itertools.product('AB',repeat=k):
        for l in ('10','00','0'):
          toks=['D']+list(w); nmax=2**(k+3)
          J=junkset(l,toks,nmax)
          if not J: continue
          D=[n for n,t in J if danger(t,2**(k+4))]
          js=[n for n,_ in J]
          print(f"{l:>2}|D{''.join(w):<10} junk for n in {min(js)}..{max(js)} ({len(js)})  dangerous for {D}")

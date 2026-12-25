"""No cut of 65 zeros or less can give a halt-free table for 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---.

The machine's own words have the form A 0^g0 111 0^g1 111 ... with long odd gaps.  A here is the first word of cycle 3,084 of the
machine's own run, where 18 and more islands 111 with odd gaps of at least 65 zeros follow.  This builds such a word with every gap >= T, such that
one cycle later there is one giant gap with a chain of short gaps behind it, and the next cycle halts once the giant gap is replaced by a gap of
G >= T zeros.  So a table that treats all odd gaps of T or more zeros alike always contains a halting tape.

usage: python3 no_cut_works.py T G Z1 Z2 ...     Z: the wanted short gaps, for example
       python3 no_cut_works.py 65 67 5 3 5 1 5 3 3 1 7 1 7 7 3 5 3 1 5
First compares the fast cycle with cell-by-cell runs on 12 random words.
"""
import sys,random
T="1RB0LE1RC0RF0RD0RB1RE0RC1LA0LA1RA---"
A="110001110001110000011101110101111101110000011100000111"
def cycle(word,r,limit=2000000):
    """word: list of 1 and [zeros]; main gap huge with remainder r mod 4. returns word at next start (or None at a halt), exact, any gap sizes"""
    l=[]
    def push(c,k=1):
        if c: l.append(1)
        elif k:
            if l and l[-1]!=1: l[-1]=[l[-1][0]+k]
            else: l.append([k])
    def pop():
        if not l: return 0
        t=l[-1]
        if t==1: l.pop(); return 1
        if t[0]==1: l.pop()
        else: l[-1]=[t[0]-1]
        return 0
    for x in word: push(1) if x==1 else push(0,x[0])
    push(0,r)
    for c in (1,0,1,1,1,0): push(c)
    bs=[None];f=[1];q=0        # blocks, last = front, None = the main one (never used up)
    for st in range(limit):
        if not f:
            n=bs[-1]
            if q==3:
                if len(bs)==1:
                    while l and l[-1]!=1: l.pop()
                    return l
                if n>0:
                    push(0,2*n-2)
                    for c in (1,1,1,0): push(c)
                    bs.pop(); continue
            if q==2:
                f=[pop()];q=0
                if len(bs)==1: continue
                m=bs[-2]
                if m is None: bs[-1]+=1
                elif m>0: bs[-2]-=1;bs[-1]+=1
                else:
                    a=bs[-3]; bs[-3:]=[None if a is None else n+2+a]
                continue
            if n is None: f=[0,1]
            elif n: bs[-1]-=1;f=[0,1]
            else: bs.pop();f=[0,0]
        if q==0 and f[-1]==1 and len(l)>=6 and l[-1]==[1] and l[-2]==l[-3]==l[-4]==1 and l[-5]==[1] and l[-6]==1:
            # cells of f that are blocks go back to blocks
            while len(f)>=3 and f[0]==0:
                if f[1]==1: bs[-1]=None if bs[-1] is None else bs[-1]+1
                else: bs.append(0)
                f=f[2:]
            if len(f)==1 and len(l)>=7 and l[-7]!=1 and l[-7][0]>=5:
                k=(l[-7][0]-1)//4
                if len(bs)>1:
                    if bs[-2] is not None: k=min(k,bs[-2]);bs[-2]-=k
                    bs[-1]+=3*k
                l[-7]=[l[-7][0]-4*k]
        x=f.pop();i=6*q+3*x
        if T[i]=='-': return None
        q=ord(T[i+2])-65
        if T[i+1]=='R': push(int(T[i]))
        else: f+=[int(T[i]),pop()]
    raise RuntimeError
def conv(s):
    o=[]
    for c in s:
        if c=='1': o.append(1)
        elif o and o[-1]!=1: o[-1][0]+=1
        else: o.append([1])
    return o
def sh(w): return ''.join('1' if x==1 else ('0'*x[0] if x[0]<5 else '(%d)'%x[0]) for x in w)
if __name__=='__main__':
    # check against cells
    random.seed(1)
    def raw(s,r):
        K=600+r;L=[int(c) for c in s]+[0]*K+[1];tape=dict(enumerate(L));p=len(L);q=4;first=True
        for st in range(10**8):
            x=tape.get(p,0);i=6*q+3*x
            if T[i]=='-': return None
            tape[p]=int(T[i]);p+=1 if T[i+1]=='R' else -1;q=ord(T[i+2])-65
            if q==4 and p>max(tape) and tape[p-2]==0==tape[p-3]:
                t=''.join(str(tape[j]) for j in range(min(tape),max(tape)+1)).rstrip('1');return t.rstrip('0') 
    ok=0
    for _ in range(12):
        s=A+'0'*(2*random.randint(6,40)+1)+'111'
        for _ in range(random.randint(0,5)): s+='0'*random.choice([1,3,5,7,9,21])+'111'
        r=random.choice([1,3]);a=cycle(conv(s),r);b=raw(s,r)
        a=None if a is None else ''.join('1' if x==1 else '0'*x[0] for x in a)
        if a!=b: print('DIFF',s[:200],r,(a or '')[:200],(b or '')[:200],sep='\n')
        else: ok+=1
    print('agree',ok,'of 12')

    T0=int(sys.argv[1]);z=[int(x) for x in sys.argv[3:]];G=int(sys.argv[2])
    W=lambda gs: conv(A)+[y for g in gs for y in ([g],1,1,1)]
    def img(gs,r): return cycle(W(gs),r)
    for r in (1,3):
      for last in range(T0+(T0+1)%2,T0+60,2):
        gs=[last];ok=True
        for i in range(len(z)-1,-1,-1):
            found=None
            for d in range(-80,81,2):
                g=3*gs[0]+d
                if g<T0: continue
                g|=1
                w=img([T0+T0//2|1,g]+gs,r)
                if w is None: print('halt');continue
                tail=[x if x==1 else x[0] for x in w]
                want=[y for t in z[i:] for y in (1,1,1,t)]+[1,1,1]
                if tail[-len(want):]==want and isinstance(tail[-len(want)-1],int) and tail[-len(want)-1]>=T0: found=g;break
            if found is None: ok=False;break
            gs=[found]+gs
        if ok:
            w=img(gs,r);S=[x if x==1 else x[0] for x in w]
            print('T',T0,'r',r,'gaps of the first word',gs);print('image',sh(w)[:900])
            js=[j for j,x in enumerate(S) if x!=1 and x>=T0]
            print('long gaps in image',[S[j] for j in js])
            for r2 in (1,3):
                w2=list(w);w2[js[0]]=[G];x=cycle(w2,r2);print('long gap set to',G,'r',r2,'->','HALT' if x is None else 'no halt','; cell by cell:','HALT' if raw(''.join('1' if y==1 else '0'*y[0] for y in w2),r2) is None else 'no halt')
            sys.exit()
    print('not found')

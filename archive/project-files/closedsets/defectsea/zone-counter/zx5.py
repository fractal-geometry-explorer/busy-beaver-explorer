# window + domain-phase-stack abstraction
import sys,collections
M='1RB0RC_0LA0RA_0LD0RA_1LE---_0LF1LB_1LA1LD'
tr={}
for q,g in enumerate(M.split('_')):
    for y in (0,1):
        t=g[3*y:3*y+3]
        tr[(q,y)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
L=int(sys.argv[1]); PB=30
def gen(p,mode):
    P=PB+((p-PB)%3)    # P ≡ p -> slots at offsets ≡ p
    b=['10']*P; b[P-1]='00'
    if mode: b[P-1-2]='00'
    return ''.join(b)
def step(W,p,mode,maxsteps=400000):
    g=gen(p,mode); Pold=len(g)//2; tape=list(map(int,W+g)); cut=len(W)
    h=len(tape)-2; q=3; lo=0; hi=len(tape)-1
    T=collections.defaultdict(int,{i:v for i,v in enumerate(tape)})
    crossedR=False
    for s in range(maxsteps):
        y=T[h]; t=tr[(q,y)]
        if t is None: return ('HALT',)
        w,d,nq=t; T[h]=w; ph_=h; h+=d; q=nq
        if ph_<cut<=h: crossedR=True        # moved right across cut
        if ph_>=cut>h and crossedR and ph_>=cut+2 : return ('WIGCROSS',)
        if h<lo: lo=h
        if h>hi: hi=h
        elif ph_==hi and h<ph_ and q==3:
            cells=''.join(str(T[i]) for i in range(lo,hi+1))
            N=len(cells); c=L if (N-L)%2==0 else L+1
            k=(N-c)//2-Pold
            if k<0: return ('NEG',)
            dropped=cells[c:c+2*k]
            for j in range(0,2*k,2):
                if dropped[j:j+2] not in ('10','00'): return ('DIRTY',dropped)
            rest=cells[c+2*k:]
            for j in range(0,len(rest),2):
                if rest[j:j+2] not in ('10','00'): return ('RDIRTY',)
            defs=[j//2 for j in range(0,2*k,2) if dropped[j:j+2]=='00']
            return (cells[:c],k,defs)
    return ('LONG',)
SMAX=int(__import__('os').environ.get('SMAX','8'))
def nxt(state):
    W,stk=state
    outs=[]
    inputs=[('F',len(stk)-1)]+[('C',i) for i in range(len(stk))]
    for kind,i in inputs:
        p=stk[i]
        r=step(W,p,1 if kind=='F' else 0)
        if len(r)<3: outs.append((kind,p,r)); continue
        W2,k,defs=r
        ns=list(stk[:i+1]) if kind=='C' else list(stk)
        ns=[(x+k)%3 for x in ns]
        for j in sorted(defs,reverse=True):
            if j%3!=ns[-1]: ns.append(j%3)
        if len(ns)>SMAX: outs.append((kind,p,('STACK',))); continue
        outs.append((kind,p,(W2,tuple(ns))))
    return outs
if __name__=='__main__':
    rows=[l.split()[2] for l in open('raw.txt')]
    # start from a real config: window = first L cells (parity) ; p1 / S from real tape
    cells=rows[int(sys.argv[3])]; N=len(cells); c=L if (N-L)%2==0 else L+1
    rest=cells[c:]; P=len(rest)//2
    # slots of bulk: right-index r≡2 -> offset j=P-1-r
    defs=[j for j in range(P) if rest[2*j:2*j+2]=='00' and P-1-j>0]
    bulkp=(P-3)%3
    stk=[]; 
    for j in sorted(defs,reverse=True):
        if not stk or stk[-1]!=j%3: stk.append(j%3)
    p1=stk[-1] if stk else bulkp; S=frozenset(stk[:-1])|{bulkp}
    stk=[bulkp]+[x for x in stk if True]
    st2=[]
    for x in stk:
        if not st2 or st2[-1]!=x: st2.append(x)
    start=(cells[:c],tuple(st2)); print('start',start[1])
    seen={start:None}; Q=collections.deque([start]); ev=collections.Counter(); lim=int(sys.argv[2])
    while Q and len(seen)<lim:
        s=Q.popleft()
        for kind,p,r in nxt(s):
            if len(r)!=2:
                ev[r[0]]+=1
                if ev[r[0]]<=1:
                    path=[]; x=s
                    while x is not None: path.append(x); x=seen[x]
                    print(r[0],kind,p,'depth',len(path))
                    for x in path[::-1][-6:]: print('  ',x[1],x[0])
                continue
            if r not in seen: seen[r]=s; Q.append(r)
    print(len(seen),len(Q),ev)

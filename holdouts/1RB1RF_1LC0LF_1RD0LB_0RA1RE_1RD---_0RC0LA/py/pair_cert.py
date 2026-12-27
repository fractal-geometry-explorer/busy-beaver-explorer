"""Separation certificate for counter digit pairs (README, "Carries that reach each digit").

usage: XPF=path/to/xpass_fast python3 py/pair_cert.py A|E PASS1,PASS2,...   (xpass_fast: g++ -O2 py/xpass_fast.cpp)

At each given pass, read the body as lean/Clock.lean's annotated tokens (far end first from xpass_fast -tok -at).
For every pair of neighbouring digits (X nearer, Y farther) it bounds the pair value 8*gap + ph at the next overflow
from below: its value now, plus Phi(suffix from X, 1) - 1 carries that must still reach X before a carry leaves
the top (run_pot, pot_atc; best ghost bit per digit), minus 4 for each wall that can still cross X or be eaten by Y
(hv_atc).  A pair whose bound is at least 46 is at least 4 W's apart at overflow.  It prints the pairs that fail.
"""
import os,subprocess,sys
S=sys.argv[1]; pts=list(map(int,sys.argv[2].split(',')))
o=subprocess.run([os.environ.get('XPF','./xpass_fast'),S,str(max(pts)+2),'-tok','-at',','.join(map(str,pts))],capture_output=True,text=True,timeout=6000).stdout
K={(2,2):'W',(2,3):'w',(2,5):'a',(2,1):'b',(3,4):'c',(4,3):'d',(3,5):'f',(3,7):'ca'}
def inv(x,r):
    if r<=0: return 0
    o=r%2==1
    return {'a':2*r-1 if o else 2*r,'d':2*r-1 if o else 2*r-2,'c':2*r if o else 2*r-1,'b':2*r+1 if o else 2*r}[x]
def G(x,k,R):
    m=lambda v:max(R,v)
    if x in 'acf': return m(inv('b',R-1)) if not k else m(inv('d',R))
    if x=='b': return m(inv('a',R)) if not k else m(inv('c',R))
    if x=='d': return m(inv('a',R-1)) if not k else m(inv('c',R-1))
def AG(x,R):
    if x in ('W','w'): return R
    if x=='ca': return max(G('a',ka,G('c',kc,R)) for ka in (0,1) for kc in (0,1))
    return max(G(x,k,R) for k in (0,1))
PH={'a':[10,8,14,12,2],'b':[5,3,9,7,0],'c':[6,4,10,8,1],'d':[7,5,11,9,2],'f':[2,0,6,4,0]}
IX='abcdf'
for line in o.splitlines():
    if not line.startswith('AT'): continue
    v=list(map(int,line.split('|')[0].split()[3:])); t=int(line.split()[1])
    runs=[tuple(v[i:i+3]) for i in range(0,len(v),3)]
    toks=[]   # far first
    for p,q,n in runs: toks+= [K.get((p,q),('?',p,q))]*n if (p,q)!=(2,2) else ['W']*n
    # the body: the token stretch between the last other group in the far half and the first one near the head;
    # Phi counts from R = 1 at its far end, a lower bound whatever the far groups need
    start=0
    for i,x in enumerate(toks):
        if not isinstance(x,str): start=i+1
        if i>len(toks)//2: break
    end=len(toks)
    for i in range(len(toks)-1,start,-1):
        if not isinstance(toks[i],str): end=i
    body=toks[start:end]  # far first
    # potential at each token (arrivals needed there for 1 carry to leave the top)
    R=1; phi=[]
    for x in body:
        R=AG(x,R); phi.append(R)
    # digits list far first: (index, state near, state far, phi at token)
    digs=[]; gap=0; walls=0
    for i,x in enumerate(body):
        if x=='W': gap+=1; continue
        if x=='w': walls+=1; continue
        if x=='ca':
            digs.append([i,'c',gap,walls,phi[i]]); digs.append([i,'a',-1,0,phi[i]])  # far part c, then the a at gap -1
        else: digs.append([i,x,gap,walls,phi[i]])
        gap=0; walls=0
    # digs far first; entry j: gap/walls = cells on far side?  we recorded cells before (farther than) this digit
    totw=sum(1 for x in body if x=='w')
    bad=[]; wn=totw
    for j in range(1,len(digs)):
        Y=digs[j-1]; X=digs[j]   # Y farther, X nearer
        g=X[2]; wg=X[3]      # cells between Y and X (recorded at X, those seen since Y)
        wn-=wg
        if X[2]==-1: continue
        val=8*g+PH[X[1]][IX.index(Y[1])]
        A=X[4]-1
        E=2*wn+wg
        if val+A-4*E<46: bad.append((j,X[0],g))
    print(t,'digits',len(digs),'walls',totw,'pairs failing',len(bad),'last failing (digit from far, token idx, gap):',bad[-3:] if bad else None,'body tokens',len(body))

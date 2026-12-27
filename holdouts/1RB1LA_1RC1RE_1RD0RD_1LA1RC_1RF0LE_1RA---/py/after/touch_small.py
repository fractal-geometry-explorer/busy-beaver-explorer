"""Check lean/Touch.lean cell by cell: random tapes right of a stock.

Left of a stock of 400 words stand the string midE of lean/Shield.lean and four digits.  Right of it stand random cells, the head somewhere in them in a random state,
or (two tapes of three) one of three strings of the real run, the tail of a counter with the head behind it, a gap and then random cells.  Every time the head
steps on the first cell of what is left of the stock (a touch) the script checks what `touch_rule` says: at most two packets cross, at most 13 words are lost, and the digits have
counted exactly the packets that crossed.

usage: python3 touch_small.py [TAPES] [STEPS]     (default 1000 200000, about a minute)
"""
import random,sys
from between import *
T={'A0':(1,1,'B'),'A1':(1,-1,'A'),'B0':(1,1,'C'),'B1':(1,1,'E'),'C0':(1,1,'D'),'C1':(0,1,'D'),'D0':(1,-1,'A'),'D1':(1,1,'C'),'E0':(1,1,'F'),'E1':(0,-1,'E'),'F0':(1,1,'A')}
N=400
def value(cells,M):
    """the digits of the counter, nearest cell first"""
    v=0; k=0; f=1
    while k<len(cells):
        n=0
        while cells.startswith('110101',k): k+=6; n+=1
        for d in (3,1,2,0):
            if cells.startswith(M[d],k): break
        else: return None
        k+=len(M[d]); v+=d*f; f*=4
    return v
def run(rng,M,E,left,steps,C):
    S=''.join(rng.choice('01') for _ in range(rng.randrange(0,60))) if rng.random()<.5 else ''.join(rng.choice(('10101011','110101','101011','1','0','1111')) for _ in range(rng.randrange(0,14)))
    R=S+'0'*rng.choice((0,8,60)); far=[int(c) for c in left][::-1]; edge=len(far)               # words end at edge+8n
    if rng.random()<.33: p=rng.randrange(len(R)) if R else 0; q=rng.choice('ABCDEF')
    else: x=(TAIL+rng.choice(C))[::-1]; p=len(x); q='D'; R=x+'0'*rng.randrange(4,4000)+R
    t=far+[int(c) for c in '10101011'*N+R]+[0]*4000; p+=edge+8*N
    n=N; touches=packets=0; lost=0; st=0; end='steps'
    lo=None; b=edge+8*n
    while st<steps:
        x=T.get(q+str(t[p]))
        if x is None: end='halt'; break
        t[p],d,q=x; p+=d; st+=1
        if p<b:                                  # a touch
            touches+=1; b=edge+8*n; lo=p; c=0; pk=0; inside=False
            assert q in 'AE'
            while True:
                if p<lo: lo=p
                if p<edge and not inside: packets+=1; pk+=1
                inside=p<edge or inside and p<edge+8*(n-10)
                x=T.get(q+str(t[p]))
                if x is None: end='halt'; break
                t[p],d,q=x; p+=d; st+=1
                if p>=b+11 or st>steps*2: break
            if end=='halt' or st>steps*2: break
            edge+=4*pk                           # a packet makes the tape left of the stock four cells longer
            k=0                                  # the words that are still there
            while k<n and t[edge+8*k:edge+8*k+8]==WD: k+=1
            assert pk<=2 and n-k<=(5,9,13)[pk],(n,k,pk)
            lost=max(lost,n-k); n=k; b=edge+8*n
            e=''.join(map(str,t[edge-1::-1])); assert e.startswith(E); assert value(e[len(E):],M)==packets%256
            if n<20 or packets>=255: end='used up'; break
        if p>=len(t)-9 : end='edge'; break
    return touches,packets,N-n,lost,end
TAIL='1111111101'
WD=[int(c) for c in '10101011']
if __name__=='__main__':
    a=[int(x) for x in sys.argv[1:]]+[1000,200000][len(sys.argv)-1:]
    s=open(os.path.join(HERE,'..','..','lean','Shield.lean')).read(); cells=lambda n,x: ''.join('1' if int(x,16)>>i&1 else '0' for i in range(int(n)))
    M=[cells(*x) for x in re.findall(r'bs\s+(\d+)\s+(0x\w+)',re.search(r'def ms1 : Mark := ⟨(.*?)⟩',s,re.S)[1])]; L=lean_tape(); E=L[2]
    left=E+''.join('110101'*12+M[0] for _ in range(4)); C=[L[0],'110101111111110101010111111111111101','11010101011111110101111111111111110101010111111111111101']; rng=random.Random(1); tot=[0]*3; worst=0; ends={}
    for i in range(a[0]):
        x=run(rng,M,E,left,a[1],C); tot=[u+v for u,v in zip(tot,x)]; worst=max(worst,x[3]); ends[x[4]]=ends.get(x[4],0)+1
    print(a[0],'tapes:',tot[0],'touches,',tot[1],'crossed the stock as an ordinary packet,',tot[2],'words lost, at most',worst,'in one touch'); print('ends:',ends)

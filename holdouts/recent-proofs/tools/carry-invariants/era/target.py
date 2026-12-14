"""Targeted samples: N with low digits 0^a 1 2^b 1 (lowest first), random grammar era-end chain. Record whether the
change of era halts, the phases (erachange.phases) and the wave's state at each word start (first leftward crossing
after the carry has passed the chain's end)."""
import sys, json, random
P=__import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)),'../../../..')+'/1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LB---/py'
sys.path.insert(0,P)
from wordchain import tape_left, tape_right, jump, show
from erachange import phases, bounds
M=sys.argv[1]; K=int(sys.argv[2]); rnd=random.Random(int(sys.argv[3]))
T={}
for s,row in enumerate(M.split('_')):
    for b in (0,1):
        t=row[3*b:3*b+3]
        if t[2]!='-': T[(s,b)]=(int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
def sample():
    a=rnd.choice([0,0,0,1,1,2]); b=rnd.choice([1,1,1,2,2,3]); hi=rnd.randint(0,3)
    digs=[0]*a+[1]+[2]*b+[1]+[rnd.randint(0,2) for _ in range(hi)]
    nw=len(digs); n=sum(d*3**i for i,d in enumerate(digs))
    m=rnd.randint(1,3)
    W=[rnd.randint(1,4)]+[rnd.randint(0,4) for _ in range(2*m)]
    w0=[[rnd.randint(0,1) for _ in range(k)] for k in W]; j,w=jump(w0); w=w or w0
    return a,b,n,nw,w
for _ in range(K):
    a,b,n,nw,w=sample()
    L=tape_left(n,nw); R=tape_right(w); tape={}
    for i,c in enumerate(L): tape[i-len(L)]=int(c)
    for i,c in enumerate(R): tape[i]=int(c)
    pos,end=bounds(w); p=0; s=0; past=False; wave={}; halt=False
    for k in range(400000):
        bb=tape.get(p,0)
        if (s,bb) not in T: halt=True; break
        x=T[(s,bb)]; tape[p]=x[0]; q=p; p+=x[1]; s=x[2]
        if p>=end: past=True
        if past and x[1]<0:
            for i,ps in enumerate(pos):
                if q==ps and i not in wave: wave[i]='ABCDEF'[s]
            if q==1 and 'ev' not in wave: wave['ev']='ABCDEF'[s]
        if past and 'ev' in wave and p<-3*nw-3: break
    ph,_=phases(w)
    print(json.dumps(dict(halt=halt,a=a,b=b,n=n,nw=nw,chain=show(n,nw,w),ph=ph,wave=[wave.get(i,'-') for i in range(len(pos))],ev=wave.get('ev','-'))),flush=True)

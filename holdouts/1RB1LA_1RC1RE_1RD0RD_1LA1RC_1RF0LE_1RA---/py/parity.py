"""Does the second collapse of the run in follow.py change the parity of the distance?  Small rows with its real strings.

  python3 parity.py flip N SEED          N rows, 2*10^8 plain steps each (regular/parity.c): parity at all blank checkpoints
  python3 parity.py edge N SEED          N short rows: the head at the old left edge, how far that edge moves, the grid of pairs
  python3 parity.py far J K SEED WALL    K blocks, the first J (at most 5) as in the real row: follow by jumps for WALL seconds
"""
import random,subprocess,sys
from collections import Counter
from follow import *
S=None
def rows(N,seed,ks,his):
    global S
    if S is None: S=last_row()[2]
    rng=random.Random(seed)
    for _ in range(N):
        k=rng.choice(ks); hi=rng.choice(his)
        yield ''.join(W*c for W,c in tape(S[:k]+[S[-1]],[rng.randrange(13,hi) for _ in range(k)]))
def flip(N,seed):
    x=subprocess.run([cc('parity'),str(2*10**8)],input='\n'.join(rows(N,seed,[1,2,3,5,8,13,20,26],[60,200,800])),capture_output=True,text=True).stdout.split('\n')[:-1]
    print(dict(Counter(' '.join(p.split(':')[0] for p in l.split()) for l in x)),'(parities seen at the blank checkpoints of each row; 1 = odd, changed by the collapse)')
def grid(w):
    """offsets from the first 1 at which the row splits into pairs 10 and 11"""
    w=w[w.index('1'):]; return [o for o in range(3) if all(w[j]=='1' for j in range(o,len(w)-1,2))]
def edge(N,seed):
    c=Counter()
    for row in rows(N,seed,[1,2],[60]):
        O=3000; t=[*'0'*O+row+'1'+'0'*60000]; e=t.index('1'); i=O+len(row)-1; q=0; hi=i+1; at=None
        while True:
            if i==e-1 and at is None: at='ABCDEF'[q]+' '+''.join(t[i:i+22])
            y=t[i]
            if at and q==3 and y=='0' and i==hi+1 and t[i-9:i]==[*'011111111']: break
            a=TT[q,y]; t[i]=a[0]
            if a[0]=='1' and i>hi: hi=i
            i+=a[1]; q=a[2]
        c[at,'edge moves left by %d'%(e-t.index('1')),'grid before %s after %s'%(grid(row),grid(''.join(t[:i]))),'displacement odd' if (i-1-(O+len(row)-1))%2 else 'displacement even']+=1
    for k,v in c.items(): print(v,'rows:',*k,sep='  ')
def far(j,k,seed,wall):
    _,_,S,B0=last_row(); rng=random.Random(seed); m=[0,None]; B=B0[:j]+[rng.randrange(30,300) for _ in range(k-j)]
    def log(r,z0,z,nt):
        if z0<0:
            p=r.s.pos
            if p%2!=m[1] or p<m[0]//2: print('odd' if p%2 else 'even','from right end',e(p),'(before:',e(m[0])+')')
            m[:]=[p,p%2]
    r=Run(tape(S[:k]+[S[-1]],B),log=log); print(r.go(wall),'- right end',e(m[0]),'cells out')
if __name__=='__main__':
    a=sys.argv[1]; b=[int(x) for x in sys.argv[2:]]; {'flip':flip,'edge':edge,'far':far}[a](*b)

"""The list model of the odometer: the tape at every return to the right end, computed from block lengths and digits only.

    g++ -O2 -o /tmp/lists c/lists.cpp
    python3 py/odometer/listmodel.py /tmp/lists real 3e6      the real run, from step 59,567 (after the start-up) on
    python3 py/odometer/listmodel.py /tmp/lists random 200    random lists of the first kind (no odd block)

State: left end L, first block n1, walls [r, D] (r merged walls, digit D), for every inner block a number P, and c for the
last block.  An inner block has 3P + G(left wall) + H(right wall) words; P falls by 2 per full turn of the wall on its left (by 1
per short turn while that wall is folded into the left end); at P = 0 the two walls merge.  See README, "The list model".
Not covered: an odd block running out between two walls (the model stops with an error there)."""
import random, subprocess, sys
give={1:(1,2,2,1),2:(1,2,1,2)}; take={1:(1,-2,0,-2),2:(0,-1,0,-2)}
G={k:[sum(v[:d])-3*d for d in range(4)] for k,v in give.items()}
H={k:[sum(v[:d]) for d in range(4)] for k,v in take.items()}
E={k:[sum(v[:d]) for d in range(4)] for k,v in give.items()}
t=lambda r:1 if r==1 else 2
class Lists:
    def __init__(s,L,n1,W,P,c,phi): s.L,s.n1,s.W,s.P,s.c,s.phi=L,n1,[list(w) for w in W],list(P),c,phi
    def key(s):
        W=s.W;b=[s.n1]
        for i,p in enumerate(s.P):
            b.append(3*p+G[t(W[i][0])][W[i][1]]+H[t(W[i+1][0])][W[i+1][1]])
        b.append(s.c+E[t(W[-1][0])][W[-1][1]])
        return s.L,b,[tuple(w) for w in W]
    def tape(s):
        L,b,W=s.key();o=L+'100'*b[0]
        for (r,D),n in zip(W,b[1:]):
            if r==1: w=('1010','0','1110','1')[D]
            else: w=('1010'*r,'1010'*(r-1)+'1000','1110'+'1010'*(r-1),'1110'+'1010'*(r-2)+'1000')[D]
            o+=w+'100'*n
        return o+'11'
    def trip(s):
        W=s.W;k=len(W);j=k-1;fold1=lambda:s.n1==0 and W[0][1]==1
        # find wall to move
        while j>=0 and W[j][1]==3: j-=1
        def reset(i0):   # walls i0.. reset by carry; inner P to the right of wall i drop by 2
            for i in range(i0,k):
                W[i][1]=0
                if i<k-1: s.P[i]-=2
                else: s.c+=6
        zig=False;ev='';neutral=False
        if j==0:
            r,D=W[0]
            d=take[t(r)][D]
            if s.n1+d<0:   # cannot move: fold (short wrap)
                assert D==1,('D',s.L,s.n1,W)
                need=1 if r==1 else 0
                assert s.n1==need,(s.n1,r,s.L)
                zig=True;ev='fold1'
                if s.L=='110': s.L='10';nr=r
                else: s.L='110';nr=r-1
                s.n1=0;W[0]=[nr,0]
                if k>1: s.P[0]-=1
                else: raise Exception('last wall folded')
                reset(1)
            else: s.n1+=d;W[0][1]+=1;reset(1)
        elif j>0: W[j][1]+=1;reset(j+1)
        else:
            r=W[0][0]
            if s.L=='110': s.L='';reset(0)
            elif s.L=='10':
                if s.n1>=1: s.L='';s.n1-=1;reset(0)
                else: zig=True;ev='fold10';neutral=True;s.L='10';reset(0);W[0][0]-=1
            else:
                zig=True
                if s.n1>=1: s.L='10';s.n1-=1;reset(0)
                else: ev='fold0';s.L='110';reset(0);W[0][0]-=1
        # absorb empty first wall
        if W[0][0]==0:
            if len(W)==1: raise Exception('last wall folded')
            s.n1=3*s.P.pop(0);W.pop(0)
        # merges
        i=0
        while i<len(s.P):
            if s.P[i]==0:
                assert W[i][1]==0 and W[i+1][1]==0,('merge digits',W[i],W[i+1])
                W[i][0]+=W[i+1][0];W.pop(i+1);s.P.pop(i);ev+='m'
            else: i+=1
        if neutral: s.phi^=1
        elif zig:
            if s.phi==0: s.c+=1;s.phi=1;ev+=' B'
            else:
                assert s.c%3==0,s.c
                s.P.append(s.c//3);W.append([1,1]);s.c=-1;s.phi=0;ev+=' E'
        return ev


def lines(init,steps):
    p=subprocess.Popen([SIM,'0',str(steps)]+([init] if init else []),stdout=subprocess.PIPE,text=True)
    for l in p.stdout:
        a=l.split()
        yield a[0],a[1]
def cmp(m,gen,verbose=False):
    n=0;ev={}
    for st,x in gen:
        if st=='HALT': return 'HALT '+x,n,ev
        y=m.tape()
        if x!=y: return 'DIFF step %s\n real  %s\n model %s %s phi%d'%(st,x.replace('100','a')[-0:][:200],y.replace('100','a')[:200],m.key(),m.phi),n,ev
        try: e=m.trip()
        except Exception as ex: return 'EXC %r step %s %s'%(ex,st,m.key()),n,ev
        for z in e.split(): ev[z]=ev.get(z,0)+1
        n+=1
    return 'ok',n,ev


def real(N):
    on = False
    for st, x in lines('', N):
        on = on or st == '59567'
        if on: yield st, x


def random_list(rg):
    L = rg.choice(['', '10', '110']); k = rg.randint(1, 4)
    n1 = rg.choice([0, 6, 12, 18]) if L == '110' else 2 * rg.randint(0, 4) + 1
    W = [[rg.choice([1, 1, 2, 3]), 0] for _ in range(k)]; P = [2 * rg.randint(1, 5) for _ in range(k - 1)]
    c = 6 * rg.randint(1, 20); phi = rg.randint(0, 1)
    return Lists(L, n1, W, P, c if phi else c - 1, phi)


if __name__ == '__main__':
    SIM = sys.argv[1]
    if sys.argv[2] == 'real':
        print(cmp(Lists('', 1, [[2, 0], [1, 0]], [26], 72, 1), real(int(float(sys.argv[3])))))
    else:
        rg = random.Random(1); T = {}
        for _ in range(int(sys.argv[3])):
            m = random_list(rg); r = cmp(m, lines(m.tape() + '0', 60000)); k = r[0][:4].strip(); T[k] = T.get(k, 0) + 1
            if k == 'DIFF': print(r[0][:300])
        print(T, '(EXC: a list outside the model: the last wall folded into the left end, or an odd block ran out)')

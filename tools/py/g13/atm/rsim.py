"""Exact run-length simulator for the hole-wandering machines, with four accelerations (the sweep, the glider,
E walking left over 1s, and a batch of plain glider pops).  Every other step is a plain machine step, so it works
from any configuration.  It is the reference the arithmetic machine (atm.py) is tested against; it agrees with a
plain simulation at every stop point to 3*10^6 steps and at all 685 round starts to 10^9 steps.

Left stack items [kind, n]: kind 0 zeros, 1 ones, 2 pairs (1 0)^n (left to right).  Right stack items [bit, n],
top = the head's cell.

usage: rsim.py <machine> <steps> [rounds|stops]     round starts (step, blocks), or every stop point"""
import sys
def parse(m):
    T={}
    for i,s in enumerate(m.split('_')):
        for r in range(2):
            t=s[3*r:3*r+3]
            T[(i,r)]=None if t[2]=='-' else (int(t[0]),1 if t[1]=='R' else -1,ord(t[2])-65)
    return T
A,B,C,D,E,F=range(6)
class Sim:
    def __init__(s,m,batch=True):
        s.T=parse(m); s.L=[]; s.R=[]; s.st=0; s.steps=0; s.batch=batch; s.halted=False
    # left stack
    def lpush(s,b,n=1):
        L=s.L
        if n==0: return
        if b==0:
            if L and L[-1][0]==1:
                # 1 0 -> a pair
                L[-1][1]-=1
                if L[-1][1]==0: L.pop()
                if L and L[-1][0]==2: L[-1][1]+=1
                else: L.append([2,1])
                n-=1
                if n==0: return
            if not L: return           # blank
            if L[-1][0]==0: L[-1][1]+=n
            else: L.append([0,n])
        else:
            if L and L[-1][0]==1: L[-1][1]+=n
            else: L.append([1,n])
    def lpushP(s,n):
        L=s.L
        if n==0: return
        if L and L[-1][0]==2: L[-1][1]+=n
        else: L.append([2,n])
    def lpop(s):
        L=s.L
        if not L: return 0
        t=L[-1]
        if t[0]==2:
            t[1]-=1
            if t[1]==0: L.pop()
            s.lpush(1); return 0
        t[1]-=1
        if t[1]==0: L.pop()
        return t[0]
    def rpush(s,b,n=1):
        R=s.R
        if n==0: return
        if R and R[-1][0]==b: R[-1][1]+=n
        elif not R and b==0: return
        else: R.append([b,n])
    def rpop(s):
        R=s.R
        if not R: return 0
        t=R[-1]; t[1]-=1
        if t[1]==0: R.pop()
        return t[0]
    def rtop(s): return s.R[-1][0] if s.R else 0
    def is_stop(s):
        R=s.R
        return s.st==E and len(R)>=2 and R[-1][0]==0 and R[-1][1]==1
    def blocks(s):
        """blocks at a stop (R = 0 1^b1 0 1^b2 ...); None if not single holes"""
        R=s.R; out=[]; i=len(R)-1
        while i>=0:
            if R[i][0]!=0 or R[i][1]!=1: return None
            if i==0: return None
            out.append(R[i-1][1]); i-=2
        return out
    def macro(s):
        """try one acceleration; True if applied"""
        st=s.st; R=s.R; L=s.L
        if st==C:
            if R and R[-1][0]==1 and R[-1][1]>=2 and L and (L[-1][0]==0 or L[-1][0]==2):
                m=R[-1][1]//2; R[-1][1]-=2*m
                if R[-1][1]==0: R.pop()
                s.lpushP(m) if L[-1][0]==2 else L.append([2,m])
                s.steps+=4*m; return True
        elif st==D:
            if R and R[-1][0]==1:
                a=s.lpop(); b=s.lpop()
                if a==0 and b==0:
                    n=R[-1][1]; R.pop(); s.lpush(1,n); s.lpush(0); s.lpush(0)
                    s.steps+=5*n; return True
                s.lpush(b); s.lpush(a)
        elif st==E:
            if R and R[-1][0]==1 and L and L[-1][0]==1:
                k=L[-1][1]; L.pop(); R[-1][1]+=k; s.steps+=k; return True
            if s.batch and len(R)>=4 and R[-1]==[0,1] and R[-2][0]==1 and R[-2][1]>=2 and R[-3]==[0,1] and R[-4][0]==1 \
               and len(L)>=2 and L[-1]==[1,1] and L[-2][0]==2 and L[-2][1]>=4:
                r=L[-2][1]; m=(r-2)//2; b1=R[-2][1]
                L[-2][1]-=2*m; R[-2][1]+=m; R[-4][1]+=3*m
                s.steps+=m*(6*(b1-2)+22)+3*m*(m-1); s.npop+=m; return True
        return False
    npop=0
    def step(s):
        if s.macro(): return
        r=s.rtop(); t=s.T[(s.st,r)]
        if t is None: s.halted=True; return
        w,d,ns=t
        if d==1:
            s.rpop(); s.lpush(w)
        else:
            s.rpop(); s.rpush(w); s.rpush(s.lpop())
        s.st=ns; s.steps+=1
    def cells(s):
        l=[]
        for k,n in s.L: l+= [1,0]*n if k==2 else [k]*n
        r=[]
        for b,n in reversed(s.R): r+=[b]*n
        return l,r
def ltoks(L):
    return ' '.join(('P%d'%n if k==2 else ' '.join([str(k)]*n) if n<6 else '%d^%d'%(k,n)) for k,n in L)
if __name__=="__main__":
    m=sys.argv[1]; N=int(float(sys.argv[2])); mode=sys.argv[3] if len(sys.argv)>3 else 'rounds'
    s=Sim(m,batch=(mode!='stops'))
    while s.steps<N and not s.halted:
        if s.is_stop():
            if mode=='stops':
                print(s.steps,'L',ltoks(s.L),'|',' '.join(map(str,s.blocks() or ['?'])))
            elif not s.L: print(s.steps,s.blocks())
        s.step()
    if s.halted: print("HALT",s.steps)

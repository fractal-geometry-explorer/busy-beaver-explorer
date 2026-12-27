import sys
import os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'tools', 'py'))
from bbtools.rleaccel import Sim, INF
M="1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---"
S=Sim(M,2,prove=("P" in __import__("os").environ))
# state: (z, gaps) gaps = tuple of ints (gaps between consecutive ones, excluding final). 
def cells_of(z,gaps):
    c=[0]*(z-1)+[1]
    for g in gaps: c+= [0]*g+[1]
    return c
def setstate(z,gaps):
    c=cells_of(z,gaps)
    if len(c)%2: c.append(0)
    R=[[0,INF]]
    blocks=[c[i]*2+c[i+1] for i in range(0,len(c),2)]
    for b in reversed(blocks):
        if R[-1][0]==b and R[-1][1]!=INF: R[-1][1]+=1
        else: R.append([b,1])
    S.L=[[0,INF]]; S.R=R; S.q=2; S.d=-1; S.steps=0; S.halted=None; S.nonhalt=None; S.past.clear()
def getstate():
    c=[]
    for b,k in reversed(S.R[1:]): c+=[b>>1,b&1]*k
    while c and c[-1]==0: c.pop()
    z=1
    i=0
    while c[i]==0: i+=1
    z+=i
    gaps=[];g=0
    for x in c[i+1:]:
        if x: gaps.append(g); g=0
        else: g+=1
    return z,tuple(gaps)
def step(z,gaps,maxm=10**6):
    setstate(z,gaps); m0=S.nmacro
    while True:
        S.run(S.nmacro+1)
        if S.halted: return 'HALT'
        if S.nonhalt: return 'NONHALT'
        if S.d==-1 and len(S.L)==1:
            if S.q==2: return getstate()
            if S.q==0:
                st=getstate()
                if st[0]==1: return (st[1][0]+1,st[1][1:])
        if S.nmacro-m0>maxm: return 'LIMIT'
def rl(gaps):
    out=[];i=0
    while i<len(gaps):
        j=i
        while j<len(gaps) and gaps[j]==gaps[i]: j+=1
        if gaps[i]==1: out.append(str(j-i))
        else: out+= [{0:'|',2:'y',3:'x'}.get(gaps[i],'g%d'%gaps[i])]*(j-i)
        i=j
    return ' '.join(out)
if __name__=="__main__":
    n=int(sys.argv[1])
    st=(2,(1,)*(n-1))
    for i in range(200):
        print(st[0],rl(st[1]))
        st=step(*st)
        if isinstance(st,str): print(st);break
        if st[0]==2 and set(st[1])=={1}: print(st[0],rl(st[1]));break

from modctl import *
import sys
C=int(sys.argv[1]); leftbad=int(sys.argv[2]); rightbad=int(sys.argv[3])
def rc(n):  # run class
    return n if n<=C else C+1+((n-C-1)%3)
def nxt(n):
    return n+1 if n<=C else C+1+((n-C)%3)
def realmod(c): return c%3 if c<=C else (c)%3  # class value
def mk(bad):
    def step(q,x):
        if q=='B': return 'B' if x==0 else 1
        if q=='Z': return 'Z' if x==0 else 1
        # q = run class
        if x==1: return nxt(q)
        # close run
        if bad and (q%3==2 if q<=C else ((q-C-1)+C+1)%3==2): return None
        return 'Z'
    return step
dl=DFA(mk(leftbad),'B'); dr=DFA(mk(rightbad),'B')
T=parse(M)
seen,halts,st=run(dl,dr,T)
print(st,len(seen),'halts',len(halts))
for h in halts[:10]: print(h)

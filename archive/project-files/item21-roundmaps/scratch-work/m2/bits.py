import sys,re
sys.path.insert(0,'/home/user/work')
from sim3 import parse
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
def enc(bl):
    return '01'+''.join(('110' if i>0 else '')+'01'*x for i,x in enumerate(bl))
def run(bl):
    """return (before, after-first-right-arrival, state at arrival)"""
    T=parse(M2); w=enc(bl); tape={i:1 for i,c in enumerate(w) if c=='1'}; h=0;q='E';n=0
    hi0=len(w)-1
    while True:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: return w,None,'HALT',n
        wr,d,q2=t
        if wr: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1; q=q2
        if h>max(max(tape),hi0):
            lo=0; hi=max(max(tape),hi0)
            return w,''.join(str(tape.get(i,0)) for i in range(lo,hi+1)),q,n
if __name__=='__main__':
    bl=list(map(int,sys.argv[1:]))
    w,a,q,n=run(bl)
    print(w); print(a, q, n)
    print(''.join(' ' if i<len(a) and i<len(w) and w[i]==a[i] else '^' for i in range(max(len(w),len(a)))))

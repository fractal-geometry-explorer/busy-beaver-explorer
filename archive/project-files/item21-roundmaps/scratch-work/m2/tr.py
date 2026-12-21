import sys,re
sys.path.insert(0,'/home/user/work')
from sim3 import parse
M2="1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA"
def enc(bl):
    return '01'+''.join(('110' if i>0 else '')+'01'*x for i,x in enumerate(bl))
def comp(s):
    s=re.sub(r'(?:0111){2,}', lambda m:' b^%d '%(len(m.group(0))//4), s)
    s=re.sub(r'(?:01){2,}', lambda m:' a^%d '%(len(m.group(0))//2), s)
    return s
def trace(bl, every_right=True, maxn=10**8):
    T=parse(M2); w=enc(bl); tape={i:1 for i,c in enumerate(w) if c=='1'}; h=0;q='E';n=0
    while n<maxn:
        s=tape.get(h,0); t=T[(q,s)]
        if t is None: print('HALT',n); return
        wr,d,q2=t
        if wr: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1; q=q2
        hi=max(tape)
        if every_right and q=='D' and h==hi+1:
            lo=min(tape); print(n,'D@R', comp(''.join(str(tape.get(i,0)) for i in range(lo,hi+1))))
        if q=='E' and h<min(tape):
            print(n,'END',comp(''.join(str(tape.get(i,0)) for i in range(h,hi+1)))); return
bl=list(map(int,sys.argv[1:])); print('START',comp(enc(bl))); trace(bl)

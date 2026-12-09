# usage: python3 mergesynth.py 1RB---_1RC1RB_1LD0RB_1LE0LD_0LF0LC_1LA1RA 0011 SEED TRIALS
# Synthetic merges, M1 orientation (slow side left, pair 0011, head arrives moving left).
# Far side: defects at offsets >= g (cell duplicated 1-3 times); the head starts far right and crosses them first.
# For each arrival phase at the pair: HALT / no 000 / destroyed / arrive X / out.
import sys,random
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from tm import parse
from collections import Counter
M=sys.argv[1]; T=parse(M); dr=-1
PAIR=sys.argv[2] if len(sys.argv)>2 else '0011'
def build(dups,R=330):
    t=[]; v=1
    for i in range(300): t.append(v); v^=1      # left background ending so that next cell != PAIR[0]
    if t[-1]==int(PAIR[0]): t.append(1-t[-1])
    base=len(t); t+= [int(c) for c in PAIR]; v=1-t[-1]
    for i in range(R):
        t.append(v)
        for k in range(dups.get(i,0)): t.append(v)
        v^=1
    return t,base
def is000(t,c): return t[c-1]==1 and t[c]==0 and t[c+1]==0 and t[c+2]==0 and t[c+3]==1
def follow(t,p,st,maxn=100000):
    p0=p; n=0; blk=None
    while 0<p<len(t)-1 and n<maxn:
        tr=T[(st,t[p])]
        if tr is None: return 'HALT'
        w,d,ns=tr; t[p]=w; p+=d; st=ns; n+=1
        if blk is None and abs(p-p0)>=10:
            cs=[c for c in range(p0-10,p0+10) if is000(t,c)]
            if not cs: return 'no 000'
            blk=cs[0]
        if blk is not None:
            if not is000(t,blk): return 'destroyed'
            if d==-1 and p==blk+3: return 'arrive '+'ABCDEF'[st]
        if p>len(t)-40: return 'out'
    return 'loop'
def trial(dups):
    t0,base=build(dups); out={}
    arr=base+len(PAIR)
    for s in range(6):
        for j in range(4):
            t=list(t0); p=len(t)-30+j; st=s; ok=True; n=0
            if T[(st,t[p])] is None or T[(st,t[p])][1]!=-1: continue
            while p>arr and n<5000:
                tr=T[(st,t[p])]
                if tr is None: ok=False;break
                w,d,ns=tr; t[p]=w; p+=d; st=ns; n+=1
                if p>len(t)-5: ok=False;break
            if not ok or p!=arr: continue
            k='ABCDEF'[st]
            if k not in out: out[k]=follow(t,p,st)
    return out
if __name__=='__main__':
    random.seed(int(sys.argv[3]) if len(sys.argv)>3 else 1)
    for g in (1,5,9,13,17,21,25,30,36):
        C=Counter()
        for _ in range(int(sys.argv[4]) if len(sys.argv)>4 else 300):
            k=random.randint(1,6); dups={}
            for i in random.sample(range(g,g+60),k): dups[i]=random.choice((1,1,1,2,3))
            for ph,o in trial(dups).items(): C[(ph,o)]+=1
        print('defects at >=',g,'cells:',dict(sorted(C.items())))

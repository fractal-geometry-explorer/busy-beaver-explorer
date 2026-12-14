# Minimal left words from which the carry automaton (head in C, a 0 to its right) halts,
# whatever lies further left. usage: python3 carryhalt.py
TMS="1RB0RB_0LC0RA_1LE1LD_0LE---_1LF0LC_1RA1LB"
tm={}
for i,g in enumerate(TMS.split('_')):
    for r in (0,1):
        x=g[3*r:3*r+3]
        tm[('ABCDEF'[i],r)]=None if x[0]=='-' else (int(x[0]),1 if x[1]=='R' else -1,x[2])
import itertools
# simulate the carry (head C on last cell of w, cell right of it 0) on finite left word w with 0inf beyond
def carry(w,maxn=10**5):
    n0=len(w); off=200
    tape={i+off:int(c) for i,c in enumerate(w)}; b=n0+off; tape[b]=0
    p=b-1; s='C'
    for n in range(maxn):
        if s=='A' and p>=b: return 'stop',p-b
        if s=='A' and p<b and False: pass
        r=tape.get(p,0); tr=tm[(s,r)]
        if tr is None: return 'halt',None
        w_,d,ns=tr; tape[p]=w_; p+=d; s=ns
        if p>b+50: return 'right',None
    return 'loop',None
# minimal halting suffixes: words w such that carry(w) halts and reads only within w
res={}
for L in range(1,15):
    for t in itertools.product('01',repeat=L):
        w=''.join(t)
        r=carry('1'+w)[0], carry('0'+w)[0]   # depends on cell beyond?
        if r[0]==r[1]=='halt':
            # minimal: no proper suffix already halting regardless
            if not any(w.endswith(h) for h in res): res[w]=1
print(len(res)); print(sorted(res,key=len)[:60])

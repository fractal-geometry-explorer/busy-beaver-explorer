import sys, re, collections
sys.path.insert(0, '/home/user/busy-beaver-explorer/holdouts/1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA/py')
from roundmap import nxt
import eng
from sweepcat import comp, cut
def gen(s):
    # replace exponents >= 8 by symbols
    return re.sub(r'\^(\d+)', lambda m: '^'+m.group(1) if int(m.group(1))<8 else '^N', s)
def drs(bl):
    s=[0,1]+[0,1]*bl[0]
    for x in bl[1:]: s+=[1,1,0]+[0,1]*x
    tape=dict((i,1) for i,b in enumerate(s) if b); h=0;q='E';n=0;out=[]
    while True:
        t=eng.TR[(q,tape.get(h,0))]
        if t is None: out.append('HALT'); return out
        w,d,q=t
        if w: tape[h]=1
        else: tape.pop(h,None)
        h+=d; n+=1
        lo=min(tape); hi=max(tape)
        if q=='D' and h>hi: out.append(comp(''.join(str(tape.get(i,0)) for i in range(lo,h))))
        if q=='E' and h<lo: return out
N=int(sys.argv[1]); bl=[0,0,2]; C=collections.Counter(); first=collections.Counter()
for r in range(N):
    bl=nxt(bl)
    if r<30: continue
    c=[cut(x,20) for x in bl]
    o=drs(c)
    g=[gen(x) for x in o]
    first[g[0]]+=1
    for x in g: C[x]+=1
print(len(C), 'distinct D@R shapes;', len(first),'first')
for k,v in first.most_common(40): print(v,k)

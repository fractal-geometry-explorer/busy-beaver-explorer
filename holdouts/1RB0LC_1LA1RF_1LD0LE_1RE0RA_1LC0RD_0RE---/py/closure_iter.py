"""Does a local grammar of start shapes close?  For 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---.

A start shape is read as one chain of tokens: the fuel, the other gaps of the right block, Q with its run, then the
items left of Q (c/run_shapes.c).  Gaps are capped at CAP (CAP means "CAP or more").  The grammar is the set of
adjacent token pairs, plus the triples (fuel class, fuel minus top gap clipped to -3..4, top item).  It is seeded
from the real run's shapes; each round draws SAMPLES random starts from it (capped gaps get random values), runs
each to the next start shape with c/next_start.c, and adds every new pair and triple.  It stops when a round adds
nothing; halts are reported.

usage: python3 py/closure_iter.py SHAPES CAP SAMPLES MAXSTEPS ROUNDS SHOW NEXT_START_BINARY
  e.g. ./run_shapes 3000000000 14 40 > /tmp/real.txt
       python3 py/closure_iter.py /tmp/real.txt 3 20000 2000000 10 6 /tmp/next_start
"""
import sys, random, subprocess, collections, re
CAP=int(sys.argv[2])
NEXT=sys.argv[7]
def parse_line(l):
    m=re.match(r'S (\d+) n0=(\d+) f=(\d+) rest=([\d,]*) \|(.*)',l)
    if not m: return None
    rest=[int(x) for x in m.group(4).split(',') if x]
    toks=m.group(5).split(); trunc=toks and toks[-1]=='...'
    if trunc: toks=toks[:-1]
    items=[(t[0],int(t[1:])) for t in toks]
    return int(m.group(2)),int(m.group(3)),rest,items,trunc
def tape(n0,f,rest,items):
    s=''
    for sp,g in reversed(items):
        s+={'B':'1','M':'00110','J':'00111','0':'0','1':'1'}[sp]+'01'*g
    s+='0'+'01'*n0
    for g in reversed(rest): s+='00110'+'01'*g
    return s+'00110'+'01'*f
def cl(g): return min(g,CAP)
def dcl(f,c): return max(-3,min(4,f-c))
def chain_of(n0,f,rest,items):
    return [('F',cl(f))]+[('R',cl(g)) for g in rest]+[('Q',min(n0,5))]+[(s,cl(g)) for s,g in items]
class G:
    def __init__(s): s.big={}; s.cmp={}
    def add(s,line,src):
        p=parse_line(line)
        if not p: return []
        n0,f,rest,items,tr=p; ch=chain_of(n0,f,rest,items); new=[]
        for b in zip(ch,ch[1:]):
            if b not in s.big: s.big[b]=src; new.append(('BG',b))
        k=(cl(f),dcl(f,items[0][1]),(items[0][0],cl(items[0][1])))
        if k not in s.cmp: s.cmp[k]=src; new.append(('CMP',k))
        return new
    def dist(s):
        d={('B',0):0}; ch=True
        while ch:
            ch=False
            for a,b in s.big:
                if b in d and d[b]+1<d.get(a,99): d[a]=d[b]+1; ch=True
        return d
    def sample(s,rng,d):
        k=rng.choice(list(s.cmp)); fc,dd,top=k
        cur=('F',fc); ch=[cur]; seenQ=False
        while cur[0] not in 'BZ':
            nx=[b for a,b in s.big if a==cur and b in d]
            if seenQ==1: nx=[b for b in nx if b==top]
            if not nx: return None
            if len(ch)>9: nx=[b for b in nx if d[b]<d[cur]] or nx
            cur=rng.choice(nx); ch.append(cur)
            seenQ = 1 if cur[0]=='Q' else (2 if seenQ else 0)
        if cur[0]!='B': return None
        val=lambda c: c if c<CAP else rng.randint(CAP,CAP+6)
        qi=[i for i,t in enumerate(ch) if t[0]=='Q'][0]
        for _ in range(30):
            f=val(fc); c=val(top[1])
            if dcl(f,c)==dd: break
        else: return None
        rest=[val(t[1]) for t in ch[1:qi]]
        if any(g<1 for g in rest): return None
        n0=ch[qi][1] if ch[qi][1]<5 else rng.randint(5,9)
        items=[(top[0],c)]+[(t[0],val(t[1])) for t in ch[qi+2:]]
        return n0,f,rest,items
g=G(); rng=random.Random(1)
for l in open(sys.argv[1]):
    if '...' in l: l=l  # truncated lines still give the near bigrams
    g.add(l.replace(' ...',''),'real')
# truncated chains end without B: drop nothing, B bigrams come from the full parses
print('seed: bigrams',len(g.big),'cmp',len(g.cmp)); sys.stdout.flush()
K=int(sys.argv[3]); MAXS=sys.argv[4]
for rnd in range(int(sys.argv[5])):
    d=g.dist(); S=[]; tries=0
    while len(S)<K and tries<50*K:
        tries+=1; x=g.sample(rng,d)
        if x: S.append(x)
    out=subprocess.run([NEXT,MAXS],input='\n'.join(tape(*x) for x in S)+'\n',capture_output=True,text=True).stdout.split('\n')
    bad=collections.Counter(); new=[]
    for x,l in zip(S,out):
        if not l.startswith('S '):
            bad[l.split()[0]]+=1
            if bad[l.split()[0]]<=2: print('   ',l,x)
            continue
        for nw in g.add(l,(rnd,x)): new.append((nw,x,l))
    print('round',rnd,'samples',len(S),dict(bad),'new',len(new),'bigrams',len(g.big),'cmp',len(g.cmp))
    for nw,x,l in new[:int(sys.argv[6])]: print('   ',nw,' from',x,' ->',l[:80])
    sys.stdout.flush()
    if not new: break

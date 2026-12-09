"""Chunk lists of 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD: parsing (`parse`, the output of `simc.c`) and the canonical form
(`norm`: every adjacent b a is a pair), and a first table model of the sweeps (kept for reference).

    gcc -O2 -o simc simc.c && ./simc 1RB1RE_1LC0RC_1RA1LD_1RB0LA_0LC1RF_---1RD 3e10 > run.txt   # sweep starts, 2.5 min
    python3 xmodel.py run.txt 301
"""
import sys
# words are strings over tokens a (=10), b (=1110), E4 (=1111 end) etc.; chunk (w, n) = w (ba)^n
CARRY = {'bb': 0, 'bbbb': 1}          # kind: 0 = bb, 1 = bb bb (no block between)
TURN = {   # word: (delta, out as list of (word, f(y)) , overflow)
 'a':    (0, lambda y: [('b', y)], False),
 'b':    (1, lambda y: [('ab', y-1)], False),
 'ab':   (0, lambda y: [('bb', y)], False),
 'abbb': (0, lambda y: [('bbbb', y)], False),
 'aE4':  (0, lambda y: [('bE4', 0)], False),
 'bE4':  (1, lambda y: [('aE4', 0)], True),
 'bbbE4':(1, lambda y: [('a', 1), ('aE4', 0)], True),
 'abbE4':(0, lambda y: [('bbbE4', 0)], False),
 'abE4': (0, lambda y: [('bbE4', 0)], False),
 'bbE4': (1, lambda y: [('abE1', 0)], False),
 'abE1': (0, lambda y: [('bbE1', 0)], False),
 'bbE1': (1, lambda y: [('aE3', 0)], False),
 'aE3':  (0, lambda y: [('bE3', 0)], False),
 'bE3':  (1, lambda y: [('aE4', 0)], False),
}
def tokens(w):
    out=[];i=0
    while i<len(w):
        if w[i]=='E': out.append(w[i:]); break
        if w[i]=='<': j=w.index('>',i); out.append(w[i:j+1]); i=j+1; continue
        out.append(w[i]); i+=1
    return out
def norm(cs):
    """re-parse: every adjacent b a is a pair"""
    items=[]
    for w,n in cs:
        items+=tokens(w); items+=['X']*0; items.append(('X',n))
    out=[]; word=[]; blk=0; started=False
    # stream: tokens and ('X',n) blocks
    seq=[]
    for it in items:
        if isinstance(it,tuple):
            if it[1]: seq.append(it)
        else: seq.append(it)
    i=0; cur_w=[]; cur_n=None; res=[]
    while i<len(seq):
        it=seq[i]
        if isinstance(it,tuple) or (it=='b' and i+1<len(seq) and seq[i+1]=='a'):
            n = it[1] if isinstance(it,tuple) else 1
            i += 1 if isinstance(it,tuple) else 2
            if cur_n is None: cur_n=0
            cur_n+=n
        else:
            if cur_n is not None:
                res.append((''.join(cur_w),cur_n)); cur_w=[]; cur_n=None
            cur_w.append(it); i+=1
    res.append((''.join(cur_w),cur_n or 0))
    return res
def sweep(cs):
    """one sweep from the left end; returns (rule, new list) or None"""
    (l,p)=cs[0]
    if l=='aa': return 'Laa',[('<5>',p)]+cs[1:]
    if l=='<5>':
        if len(cs)>2 and cs[1][0]=='a' and cs[1][1]>=1: return 'L5',[('',p+1),('b',cs[1][1])]+cs[2:]
        if len(cs)==2 and cs[1]==('aE4',0): return 'L5E',[('',p+1),('bE4',0)]
        return None
    if l=='':
        if p>=2: return 'L0',[('bb',p-1)]+cs[1:]
        return None
    if l=='bb':
        if p>=2: return 'Lbb',[('b',1),('ab',p-1)]+cs[1:]
        return None
    if l!='b': return None
    i=1; outc=[]
    while i<len(cs) and cs[i][0] in CARRY and cs[i][1]>=0 and i<len(cs)-1: i+=1
    m=i-1
    if i>=len(cs): return None
    t,y=cs[i]
    if t not in TURN: return None
    d,f,ovf=TURN[t]
    if t=='b' and y<1: return None
    if i<len(cs)-1 and y<1: return None
    if i==len(cs)-1 and (y!=0 or 'E' not in t): return None
    # block before each carried word and before the turn (if delta) gets +1
    new=[]
    bumps=[1]*m+[d]          # bump applies to the chunk before carried word j / before turn
    lead=('aa' if ovf else 'b', p+bumps[0])
    new.append(lead)
    for j in range(m):
        w,x=cs[1+j]; k=CARRY[w]
        if k==1: new.append(('a',1))
        new.append(('a',x+bumps[j+1]))
    new+=f(y)
    new+=cs[i+1:]
    return ('T'+t+('' if m==0 else '+c')), norm(new)
def parse(line):
    f=line.split(); cs=[]
    for c in f[1:]:
        if '^' in c: w,n=c.rsplit('^',1); cs.append((w,int(n)))
        else: cs.append((c,0))
    return int(f[0]),cs
if __name__=='__main__':
    import collections
    L=(parse(l) for l in open(sys.argv[1]) if not l.startswith('HALT'))
    start=int(sys.argv[2]); prev=None; cnt=collections.Counter(); bad=0; n=0
    for k,cs in L:
        if prev is not None:
            r=sweep(prev)
            if r is None or r[1]!=cs:
                bad+=1
                if bad<8: print('MISMATCH at',pk,prev,'->',cs,'model',r)
            else: cnt[r[0]]+=1
            n+=1
        if k>=start: prev=cs; pk=k
    print('checked',n,'sweeps, bad',bad); print(sorted(cnt.items()))

"""Closure census for 1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---: where do transfer starts drawn from a tape grammar lead?

The tape left of Q is read as items, nearest first: a run of g pairs and then a separator, which is a mover `M`
(00110), a mover with its last cell set `J` (00111, what `nest_head_zero0` leaves), or a single frozen bit `0` / `1`.
The left end is the real one: a mover with at least one pair on `0^inf 1`.  A start is `Cfgm false c n0 (f :: rest) L`
with n0 >= 2 and every gap of `rest` at least one pair.

Random starts are drawn from the grammar "movers below the top have a gap of at least 1, frozen bits a run of at
least GB pairs, J any gap" and run cell by cell to the next configuration of start shape (head at the right end in
state E).  The script counts halts, timeouts, ends inside the grammar and, for the others, which items fall outside.

usage: python3 py/closure_census.py N MAXSTEPS SEED GB ALPHABET      e.g.  4000 200000 1 2 MMMJ01
(ALPHABET is the multiset the separators are drawn from.)
"""
import random, sys, re, collections
TM = "1RB0LC_1LA1RF_1LD0LE_1RE0RA_1LC0RD_0RE---"
T = {}
for i, row in enumerate(TM.split('_')):
    for b in (0, 1):
        t = row[3 * b:3 * b + 3]
        T[('ABCDEF'[i], b)] = None if t == '---' else (int(t[0]), t[1], t[2])
def parse(s):
    """s: tape left-to-right (no leading 0s), head at right end in E. -> (movers rightmost-first, n0, q, items nearest-first, ok_bottom)"""
    gs=[]
    while True:
        m=re.search(r'00110((?:01)*)$',s)
        if not m: break
        gs.append(len(m.group(1))//2); s=s[:m.start()]
    m=re.search(r'((?:01)*)$',s); a=len(m.group(1))//2; s=s[:m.start()]
    if not s: return None
    q=s[-1]; s=s[:-1]
    items=[]
    while s not in('1',''):
        m=re.search(r'((?:01)*)$',s); g=len(m.group(1))//2; s=s[:m.start()]
        if s in ('1',''): items.append((g,'B' if s=='1' else 'Z')); break
        if s.endswith('00110'): items.append((g,'M')); s=s[:-5]
        elif s.endswith('00111'): items.append((g,'J')); s=s[:-5]
        else: items.append((g,s[-1])); s=s[:-1]
    else:
        items.append((0,'B' if s=='1' else 'Z'))
    return gs,a,q,items
def is_start(p):
    if p is None: return False
    gs,a,q,items=p
    return q=='0' and a>=2 and len(gs)>=1 and all(g>=1 for g in gs[1:])
def tape(items):
    out=[]
    for g,s in items:
        out+=[1,0]*g
        if s=='M': out+=[0,1,1,0,0]
        elif s=='J': out+=[1,1,1,0,0]
        elif s=='B': out+=[1]
        else: out.append(int(s))
    return out
def run_to_start(cfg,maxs):
    l=list(reversed(cfg[0])); r=[]; st='E'
    for s in range(maxs):
        if s>0 and st=='E' and not r:
            p=parse(''.join(map(str,l)).lstrip('0'))
            if is_start(p): return s,p
        x=r.pop() if r else 0
        t=T[(st,x)]
        if t is None: return s,'HALT'
        w,d,st=t
        if d=='R': l.append(w)
        else: r.append(w); r.append(l.pop() if l else 0)
        while r and r[0]==0: r.pop(0)
    return maxs,'TIMEOUT'

random.seed(int(sys.argv[3])); N=int(sys.argv[1]); TT=int(sys.argv[2]); GB=int(sys.argv[4]); ALPH=sys.argv[5]
def gen_items():
    k=random.randint(0,4); it=[]
    for i in range(k):
        sp=random.choice(ALPH)
        it.append((random.randint(0 if i==0 else (1 if sp=='M' else 0 if sp=='J' else GB),4),sp))
    it.append((random.randint(1 if k else 0,4),'M')); it.append((0,'B'))
    # item gaps: first item's gap is c (any)
    return it
def viol(items):
    v=[]
    for i,(g,s) in enumerate(items):
        if i==0: continue
        if s=='M' and g<1: v.append('M0@%d/%d after %s'%(i,len(items),items[i-1][1]))
        if s in '01' and g<GB: v.append('bit%s g%d after %s before %s'%(s,g,items[i-1][1],items[i+1][1] if i+1<len(items) else '-'))
        if s=='Z': v.append('nobot')
        if s=='B' and g>0: v.append('B g%d'%g)
        if s=='B' and items[i-1][1]!='M': v.append('B after bit')
    return v
H=collections.Counter(); ex={}
for n in range(N):
    it=gen_items(); n0=random.randint(2,5); f=random.randint(0,6); rest=[random.randint(1,4) for _ in range(random.randint(0,2))]
    cfg=(tape([(f,'M')]+[(g,'M') for g in rest]+[(n0,'0')]+it),[], 'E')
    s,p=run_to_start(cfg,TT)
    if isinstance(p,str): key=p
    else:
        v=viol(p[3]); key='ok' if not v else ' | '.join(sorted(set(v)))
    H[key]+=1; ex.setdefault(key,(n0,f,rest,it,s,p))
print('starts', N, ' halt', H['HALT'], ' timeout', H['TIMEOUT'], ' inside', H['ok'],
      ' outside', N - H['HALT'] - H['TIMEOUT'] - H['ok'])
for k, c in H.most_common(40): print(c, k, '   e.g. n0, f, rest, items:', ex[k][:4])

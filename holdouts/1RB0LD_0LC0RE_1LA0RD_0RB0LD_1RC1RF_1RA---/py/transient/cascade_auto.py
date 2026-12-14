"""cascade_auto.py: the overflow cascade of 1RB0LD_0LC0RE_1LA0RD_0RB0LD_1RC1RF_1RA--- as finite transducers.

A tape to the left of the head is seen through the calls it gets (the head stepping onto it from the right in A, C
or D) and its answers (the state in which the head comes back).  An object is a nondeterministic transducer:
graph[state][call] = set of (answer, next state).  compose(row, B) puts one region of the re-typing table
(README) in front of an object B and computes the object of the longer tape:
- before the break (the first answer outside the row's own protocol) the front makes only protocol calls and the
  row's digit value is left open (either encoding, at every call);
- after the break everything is exact for K = 3 calls, any of A, C, D;
- then states that answer like a protocol are replaced by that protocol (collapse), and the graph is minimised
  (canon).
The far end is blank tape, exact while it answers the caller's protocol; after its first answer outside it, any
further call into it is NEXT: the next overflow, left to the next cascade.  NEXT counts as allowed inside protocol
states.  In the run the far end is reached once per cascade (mode `visits`), so NEXT is never taken there.

usage:
  python3 cascade_auto.py family          # closure over chains (t0|t1)* t0 t2 and (t0|t1)* t0 t0 t2 on blank
  python3 cascade_auto.py all             # closure over every chain of the 19 rows (slow: ~20 s)
  PREOV=... python3 cascade_auto.py check FIRST LAST   # the run: parse, transcripts, post-cascade shape
  PREOV=... python3 cascade_auto.py visits FIRST LAST  # how often the cascade reaches the far end
"""
import sys, os, re, collections

T={('A', 0): (1, 1, 'B'), ('A', 1): (0, -1, 'D'), ('B', 0): (0, -1, 'C'), ('B', 1): (0, 1, 'E'), ('C', 0): (1, -1, 'A'), ('C', 1): (0, 1, 'D'), ('D', 0): (0, 1, 'B'), ('D', 1): (0, -1, 'D'), ('E', 0): (1, 1, 'C'), ('E', 1): (1, 1, 'F'), ('F', 0): (1, 1, 'A'), ('F', 1): None}
PROT={'Q0': {0: {'D': [('B', 1)]}, 1: {'C': [('E', 0), ('B', 2)]}, 2: {'C': [('E', 0)]}}, 'Q0d': {0: {'D': [('B', 1)]}, 1: {'C': [('D', 0)]}}, 'Q1': {0: {'A': [('B', 0), ('D', 1)]}, 1: {'D': [('B', 2)]}, 2: {'C': [('D', 3)]}, 3: {'A': [('B', 0)]}}, 'Q2': {0: {'A': [('C', 0)], 'D': [('C', 0)]}}}
CALLS='ACD'
class Obj:
    """explicit graph; states are hashable; start state"""
    def __init__(s,graph,start): s.g=graph; s.start=start

def reachable(O):
    seen=set([O.start]); st=[O.start]
    while st:
        s=st.pop()
        for c,outs in O.g.get(s,{}).items():
            for a,ns in outs:
                if ns is not None and ns not in seen: seen.add(ns); st.append(ns)
    return seen

def collapse(O,may=None):
    """replace states simulated by protocol chains with ('QS', frozenset((q,ph))) abstract states"""
    S=reachable(O)
    R={s:(set((q,ph) for q in PROT for ph in PROT[q]) if (may is None or may(s)) else set()) for s in S}
    changed=True
    while changed:
        changed=False
        for s in S:
            for (q,ph) in list(R[s]):
                ok=True
                for c,lst in PROT[q][ph].items():
                    if c not in O.g[s]: ok=False; break
                    for a,ns in O.g[s][c]:
                        if a=='NEXT': continue
                        if ns is None or not any(aa==a and (q,np_) in R[ns] for aa,np_ in lst): ok=False; break
                    if not ok: break
                if not ok: R[s].discard((q,ph)); changed=True
    # build new graph: states with nonempty R become QS(set), others keep transitions
    def qs_state(sset): return ('QS',frozenset(sset))
    g={}; todo=[]
    def node(s): return qs_state(R[s]) if R[s] else s
    start=node(O.start); todo=[start]
    while todo:
        n=todo.pop()
        if n in g: continue
        g[n]={}
        if isinstance(n,tuple) and n[0]=='QS':
            members=n[1]
            for c in CALLS:
                allowed=None
                for (q,ph) in members:
                    if c in PROT[q][ph]:
                        ans=set((a,(q,np_)) for a,np_ in PROT[q][ph][c])
                        allowed=ans if allowed is None else allowed  # union of members' (sound: intersection of behaviours ⊆ each)
                if allowed is None: continue
                # answers allowed by every member that accepts c
                outs=set()
                answers=None
                for (q,ph) in members:
                    if c in PROT[q][ph]:
                        a_s=set(a for a,_ in PROT[q][ph][c])
                        answers=a_s if answers is None else answers & a_s
                for a in answers:
                    nxt=set()
                    for (q,ph) in members:
                        if c in PROT[q][ph]:
                            for aa,np_ in PROT[q][ph][c]:
                                if aa==a: nxt.add((q,np_))
                    ns=qs_state(nxt); outs.add((a,ns)); todo.append(ns)
                g[n][c]=frozenset(outs)
        else:
            for c,outs in O.g[n].items():
                o2=set()
                for a,ns in outs:
                    if ns is None: o2.add((a,None))
                    else:
                        m=node(ns); o2.add((a,m)); todo.append(m)
                g[n][c]=frozenset(o2)
    return Obj(g,start)

def canon(O):
    """minimise by bisimulation and renumber canonically; returns (key, Obj)"""
    S=list(reachable(O))
    # partition refinement
    def sig(s,part):
        return tuple(sorted((c,tuple(sorted((a, part.get(ns,-1) if ns is not None else -1) for a,ns in outs))) for c,outs in O.g[s].items()))
    part={s:0 for s in S}
    while True:
        sigs={s:(part[s],sig(s,part)) for s in S}
        ids={}; newp={}
        for s in S:
            newp[s]=ids.setdefault(sigs[s],len(ids))
        if len(ids)==len(set(part.values())): part=newp; break
        part=newp
    # canonical BFS numbering from start
    order={}; q=[part[O.start]]; order[part[O.start]]=0
    rep={}
    for s in S: rep.setdefault(part[s],s)
    while q:
        b=q.pop(0); s=rep[b]
        for c in sorted(O.g[s]):
            for a,ns in sorted(O.g[s][c],key=lambda x:(x[0],str(x[1]))):
                if ns is not None and part[ns] not in order:
                    order[part[ns]]=len(order); q.append(part[ns])
    g={}
    for b,i in order.items():
        s=rep[b]
        g[i]={c:frozenset((a,order[part[ns]] if ns is not None else None) for a,ns in outs) for c,outs in O.g[s].items()}
    key=tuple(sorted((i,tuple(sorted((c,tuple(sorted(o,key=str))) for c,o in g[i].items()))) for i in g))
    return key,Obj(g,0)

PN={0: 'Q0', 1: 'Q1', 2: 'Q2', 3: 'Q0d'}
ROWS={'t0': (('1000', '1010'), 0, 0), 't1': (('110',), 0, 0), 't2': (('00', '10'), 0, 3), 't3': (('0110',), 0, 1), 't4': (('000', '010'), 0, 2), 't5': (('10',), 0, 2), 't6': (('0010', '1010'), 3, 3), 't7': (('1010',), 3, 2), 't8': (('100', '101'), 1, 0), 't9': (('11',), 1, 0), 't10': (('0', '1'), 1, 3), 't11': (('0100', '0101'), 1, 1), 't12': (('011',), 1, 1), 't13': (('00', '01'), 1, 2), 't14': (('1',), 1, 2), 't15': (('1101',), 2, 0), 't16': (('001', '101'), 2, 3), 't17': (('0001', '0101'), 2, 2), 't18': (('101',), 2, 2)}
def tw(w): return tuple(int(x) for x in w)

def compose(row,B,maxsteps=600,start_word=None):
    encs,ty,nx=ROWS[row]; ty=PN[ty]
    alts={tw(e):[tw(x) for x in encs] for e in encs}
    if HAVOC_POST:
        for r2,(e2,_,_) in ROWS.items():
            if len(e2)==2:
                for e in e2: alts.setdefault(tw(e),set()).__ior__(set(tw(x) for x in e2)) if isinstance(alts.get(tw(e)),set) else alts.__setitem__(tw(e),set(alts.get(tw(e),[]))|set(tw(x) for x in e2))
    w0=tw(start_word or encs[-1])
    g={}; start=(w0,B.start,('pre',0)); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        g[st]={}
        pre=st[2][0]=='pre'
        calls=sorted(PROT[ty][st[2][1]].keys()) if pre else CALLS
        starts=alts.get(st[0],[st[0]]) if (pre or HAVOC_POST) else [st[0]]
        for c in calls:
            outs=set()
            frontier=[(w,st[1],len(w)-1,c,0) for w in starts]
            seen=set()
            while frontier:
                x=frontier.pop()
                if x in seen: continue
                seen.add(x)
                cl,bs,pos,q,n=x
                if n>maxsteps: outs.add(('ERR',None)); continue
                if pos<0:
                    tr=B.g.get(bs,{}).get(q)
                    if tr is None: outs.add(('ERR',None)); continue
                    for a,nbs in tr:
                        if nbs is None: outs.add((a,None)); continue
                        frontier.append((cl,nbs,0,a,n+1))
                    continue
                if pos>=len(cl): outs.add((q,(cl,bs))); continue
                tt=T[(q,cl[pos])]
                if tt is None: outs.add(('HALT',None)); continue
                l=list(cl); l[pos]=tt[0]
                frontier.append((tuple(l),bs,pos+tt[1],tt[2],n+1))
            if not pre and any(a=='ERR' for a,_ in outs): continue
            o2=set()
            for a,ns in outs:
                if ns is None: o2.add((a,None)); continue
                if pre:
                    nxp=[p for aa,p in PROT[ty][st[2][1]][c] if aa==a]
                    ntr=('pre',nxp[0]) if nxp else ('post',1)
                else: ntr=('post',min(K,st[2][1]+1))
                s2=(ns[0],ns[1],ntr); o2.add((a,s2)); todo.append(s2)
            g[st][c]=frozenset(o2)
    return Obj(g,start)

def run_call(cl,c):
    pad=16; cl=[0]*pad+list(cl); pos=len(cl)-1; q=c; n=0
    while n<5000:
        if pos<0: cl=[0]*pad+cl; pos+=pad
        if pos>=len(cl): return q,tuple(int(x) for x in ''.join(map(str,cl)).lstrip('0'))
        tr=T[(q,cl[pos])]
        if tr is None: return 'HALT',None
        cl[pos]=tr[0]; pos+=tr[1]; q=tr[2]; n+=1
    return 'ERR',None

def end_aware(p,Tr):
    """blank far end called in protocol p: concrete while its answers follow p, then Tr more concrete calls
    after the first answer outside p, then NEXT (the next overflow, left to the next analysis)"""
    P=PROT[PN[p]]
    g={}; start=((),('pre',0)); todo=[start]
    while todo:
        st=todo.pop()
        if st in g: continue
        w,tr=st; g[st]={}
        if tr[0]=='pre': calls=list(P[tr[1]].keys())
        else: calls=CALLS
        for c in calls:
            a,nw=run_call(w,c)
            if nw is None: g[st][c]=frozenset([(a,None)]); continue
            if tr[0]=='pre':
                nx=[np_ for aa,np_ in P[tr[1]][c] if aa==a]
                if len(w)>40: g[st][c]=frozenset([('ERR',None)]); continue
                ntr=('pre',nx[0]) if nx else ('post',0)
            else: ntr=('post',tr[1]+1)
            if ntr[0]=='post' and ntr[1]>=Tr:
                g[st][c]=frozenset([(a,('LEAF',))]); g[('LEAF',)]={c2:frozenset([('NEXT',None)]) for c2 in CALLS}; continue
            ns=(nw,ntr); g[st][c]=frozenset([(a,ns)]); todo.append(ns)
    return Obj(g,start)

HAVOC_POST=False
K=3
def may(s): return not (isinstance(s,tuple) and len(s)==3 and isinstance(s[2],tuple) and s[2][0]=='post' and s[2][1]<K)
def norm(O):
    key,C=canon(collapse(O,may)); return key,C

def closure(base, use):
    """objects of every chain: rows `base` (far end first) on blank tape, then any rows of `use` in front"""
    objs = {}; frontier = []; edges = {}
    def add(O, p, desc):
        key, C = norm(O); k = (key, p)
        if k not in objs:
            objs[k] = (C, p, desc); frontier.append(k)
        return k
    starts = []
    for chain in base:
        B = None
        for i, r in enumerate(chain):
            raw = compose(r, end_aware(ROWS[r][2], 0) if B is None else B)
            if i < len(chain) - 1: B = norm(raw)[1]
        starts.append(add(raw, ROWS[chain[-1]][1], tuple(chain)))
    lvl = 0
    while frontier:
        lvl += 1; cur = frontier[:]; frontier.clear()
        for k in cur:
            B, p, desc = objs[k]
            for r in use:
                if ROWS[r][2] == p:
                    edges[(r, k)] = add(compose(r, B), ROWS[r][1], (r, desc))
    return objs, edges, lvl

def bad_answers(objs):
    c = collections.Counter()
    for C, p, d in objs.values():
        for s, tr in C.g.items():
            for o in tr.values():
                for a, ns in o:
                    if a in ('HALT', 'ERR', 'NEXT'): c[a] += 1
    return c

def show(objs, edges):
    names = {k: 'O%d' % i for i, k in enumerate(objs)}
    for k, (C, p, desc) in objs.items():
        print('%s answers %s, %d states' % (names[k], PN[p], len(C.g)))
        for s in sorted(C.g, key=str):
            print('    %-3s %s' % (s, '  '.join('%s->%s' % (c, ','.join('%s%s' % (a, '' if ns is None else ns)
                                                              for a, ns in sorted(o, key=str)))
                                          for c, o in sorted(C.g[s].items()))))
    print('edges (row over object -> object):')
    for (r, k), k2 in edges.items(): print('   %s over %s -> %s' % (r, names[k], names[k2]))

# ---- the run ----------------------------------------------------------------------------------------------
RW = [(r, e, ty, nx) for r, (encs, ty, nx) in ROWS.items() for e in encs]
FAM = re.compile(r'^(00|10)(1000|1010)(1000|1010|110)*$')

def tparse(cells):
    """table-row readings of cells (far end first, blank beyond), one per front protocol"""
    n = len(cells); ok = [dict() for _ in range(n + 1)]
    ok[0] = {q: None for q in range(4)}
    for j in range(1, n + 1):
        for r, e, ty, nx in RW:
            L = len(e)
            if L <= j and cells[j - L:j] == e and nx in ok[j - L] and ty not in ok[j]: ok[j][ty] = (r, j - L, nx)
    out = []
    for q in (0, 3, 1, 2):
        if q in ok[n]:
            rows = []; j = n; qq = q
            while j > 0:
                r, j2, nx = ok[j][qq]; rows.append(r); j = j2; qq = nx
            out.append(rows[::-1])
    return out

def accepts(B, trans):
    cur = {B.start}
    for i, (c, a) in enumerate(trans):
        nxt = set()
        for s in cur:
            for aa, ns in B.g.get(s, {}).get(c, ()):
                if aa == a:
                    if ns is None: return ('stop', i, a)
                    nxt.add(ns)
        if not nxt: return ('reject', i, (c, a))
        cur = nxt
    return ('ok', len(trans))

def run_mode(mode, first, last):
    here = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, here)
    from sim import load
    from parse import wf_tokens, rparse
    def step(tape, p, s):
        tr = T[(s, tape.get(p, 0))]
        if tr[0]: tape[p] = 1
        else: tape.pop(p, None)
        return p + tr[1], tr[2]
    def find_start(li):
        """the engine's call that carries off the far end: the first C at the engine word with the tape on its
        left a WF chain (to within 4 cells) and the right counter parsed"""
        tape, p, s, lo, hi = load(li); t = 0; p0 = p
        while True:
            c = tape.get(p, 0)
            if s == 'C' and abs(p - p0) < 150 and tape.get(p - 1, 0) == 1 and \
                    (c, tape.get(p + 1, 0), tape.get(p + 2, 0)) in ((0, 1, 0), (1, 1, 0), (0, 0, 0), (1, 0, 0)):
                r, _ = wf_tokens(tape, lo, p - 2, 0)
                rr, _i = rparse(tape, p + 3, max(tape) if tape else p)
                if r <= 4 and rr <= 1: return t
            p, s = step(tape, p, s); t += 1
            if p < lo: return None
    cache = {}
    def build(rows):
        key = None; B = None
        for r in rows:
            ck = (r, key)
            if ck not in cache:
                cache[ck] = norm(compose(r, end_aware(ROWS[r][2], 0) if B is None else B))
            key, B = cache[ck]
        return B
    res = collections.Counter()
    for li in range(first, last):
        t0 = find_start(li)
        if t0 is None: res['no engine start'] += 1; continue
        tape, p, s, lo, hi = load(li)
        for _ in range(t0): p, s = step(tape, p, s)
        B0 = p; b = p - 2
        pre = ''.join(str(tape.get(i, 0)) for i in range(lo, b + 1))
        if mode == 'check':
            res['pre in family' if FAM.match(pre) else 'pre not in family'] += 1
            readings = tparse(pre)
            if not readings: res['no table reading'] += 1
        trans = []; pend = None; t = 0; ov = None; extra = None; visits = 0; away = True
        while t < 3000000:
            np_, ns = step(tape, p, s); t += 1
            if p == b + 1 and np_ == b: pend = ns
            elif p == b and np_ == b + 1: trans.append((pend, ns))
            if np_ < lo and ov is None: ov = t
            if ov is not None:
                if np_ <= lo + 6 and away: visits += 1; away = False
                if np_ > lo + 40: away = True
            p, s = np_, ns
            if ov is not None and p == B0 and extra is None:
                extra = t + 20000
                post = ''.join(str(tape.get(i, 0)) for i in range(min(tape), b + 1)).lstrip('0')
            if extra is not None and t > extra: break
        res['far end reached %d times' % visits] += 1
        if mode == 'visits': continue
        out = None
        for rows in readings:
            o = accepts(build(rows), trans)
            if o[0] == 'ok' or out is None: out = o
            if o[0] == 'ok': break
        res['transcript ' + out[0]] += 1
        m = re.match(r'^(00|10)(1000|1010)*', pre); top = (len(m.group(0)) - 2) // 4 if m else 0
        res['top run >= 2 digits' if top >= 2 else 'top run < 2'] += 1
        if FAM.match(post): res['post-cascade in family'] += 1
        elif post.endswith('10') and FAM.match(post[:-2]): res['post-cascade in family + 10 at the engine'] += 1
        else: res['post-cascade other'] += 1
    for k, v in sorted(res.items()): print('%6d  %s' % (v, k))

if __name__ == '__main__':
    mode = sys.argv[1]
    if mode == 'family':
        objs, edges, lvl = closure([['t2', 't0']], ['t0', 't1'])
        print('chains (t0|t1)* t0 t2 on blank: %d objects, %d states, %d levels, bad answers %s'
              % (len(objs), sum(len(C.g) for C, p, d in objs.values()), lvl, dict(bad_answers(objs))))
        show(objs, edges)
        objs, edges, lvl = closure([['t2', 't0', 't0']], ['t0', 't1'])
        print('chains (t0|t1)* t0 t0 t2 on blank: %d objects, %d states, %d levels, bad answers %s'
              % (len(objs), sum(len(C.g) for C, p, d in objs.values()), lvl, dict(bad_answers(objs))))
        show(objs, edges)
    elif mode == 'all':
        objs, edges, lvl = closure([[r] for r in ROWS], list(ROWS))
        print('every chain of the 19 rows on blank: %d objects, %d levels, bad answers %s'
              % (len(objs), lvl, dict(bad_answers(objs))))
    else:
        run_mode(mode, int(sys.argv[2]), int(sys.argv[3]))

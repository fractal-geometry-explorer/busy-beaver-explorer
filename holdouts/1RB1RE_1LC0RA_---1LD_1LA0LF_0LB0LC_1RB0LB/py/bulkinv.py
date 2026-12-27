"""The small pieces of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB under the bulk round map (27 December 2026).

Let I0 be the pieces (a, k) with a even, k >= 1, k not 2 or 4, and k = 1 only as (4, 1).  The round map away from the
two ends is left_sweep then right_sweep (py/pairmap.py; their local rules are the theorems of lean/Rules.lean).

Claim, checked here exhaustively on a finite abstraction: for every list of pieces in I0, and whatever state the
rightward sweep is in when it reaches a piece boundary, every piece that the sweep finishes, from the third on, is in
I0 or has a odd.  Since every finished a is even in the run (README, "The pair-list map"), this says that the bulk
keeps k = 1 only as (4, 1) and never makes k = 0, 2 or 4.

How.  The cells that left_sweep makes from a list in I0 are accepted by the NFA `gen` below (each piece: for a = 0 mod 4
the runs 1, 1 and any number of runs of 3, none if k = 1; for a = 2 mod 4 any number of runs of 3; then the run of
2k + 1 + 2e cells, e = 1 iff the next piece has a = 2 mod 4, with k = 1, 3 or at least 5).  right_sweep branches only
on the cells, so it is run exactly, with its two counters cut off: a exact below 6 and otherwise kept mod 2, k exact
below 7.  That is enough to decide membership in I0.  The product of the NFA and the sweep has 1,612 to 36,288 states
depending on the starting set; it has two cyclic strongly connected components: one of 1,065 states, closed, that
finishes only pieces in I0, and one of 179 states that finishes no piece at all (a piece that never ends; pieces finished after it have a odd).  From any start at a piece
boundary at most 2 pieces are finished before one of them is entered.

  python3 py/bulkinv.py            the check
  python3 py/bulkinv.py validate   the NFA accepts left_sweep of random I0 lists, and the cut-off sweep finishes the
                                   same pieces as right_sweep on them (up to the cut-off)
Trust: our Python, exhaustive over the finite abstraction; not in Lean.
"""
import sys, collections
CAPA, CAPK = 6, 7          # a exact below CAPA (then ('B', parity)), k exact below CAPK (then ('B',))


def inc_a(v):
    if isinstance(v, tuple): return ('B', 1 - v[1])
    v += 1
    return v if v < CAPA else ('B', v % 2)


def inc_k(v):
    if isinstance(v, tuple): return v
    v += 1
    return v if v < CAPK else ('B',)


def dec_k(k):
    return k - 1 if not isinstance(k, tuple) else ('B',)   # big - 1 is still at least 6


def ok_piece(a, k):
    kb = isinstance(k, tuple)
    if not kb and (k <= 0 or k in (2, 4)): return False
    a_even = (a % 2 == 0) if not isinstance(a, tuple) else (a[1] == 0)
    if not a_even: return False
    if not kb and k == 1 and a != 4: return False
    return True


# generator: an NFA whose states emit one cell each: gen[s] = list of (cell, next state)
gen = collections.defaultdict(list)


def chain(name, bits, end):
    names = [f"{name}.{i}" for i in range(len(bits))]
    for i, b in enumerate(bits):
        gen[names[i]].append((b, names[i + 1] if i + 1 < len(bits) else end))
    return names[0]


def longrun(name, e, length=None, minlen=None):
    """the run of ones of the (10)^k part, 2k + 1 + 2e cells, then its 0; the next piece is a = 2 mod 4 iff e"""
    nxt = f"P{2 if e else 0}"
    if minlen is None:
        return chain(name, [1] * length + [0], nxt)
    first = chain(name, [1] * minlen, f"{name}.loop")
    gen[f"{name}.loop"] += [(1, f"{name}.loop2"), (0, nxt)]
    gen[f"{name}.loop2"] += [(1, f"{name}.loop")]
    return first


LR = {}
for e in (0, 1):
    LR[('k1', e)] = longrun(f"Lk1e{e}", e, length=3 + 2 * e)
    LR[('k3', e)] = longrun(f"Lk3e{e}", e, length=7 + 2 * e)
    LR[('k5+', e)] = longrun(f"Lk5e{e}", e, minlen=11 + 2 * e)   # k >= 5: 2k + 1 + 2e, any odd length >= 11 + 2e
chain("A0", [1, 0, 1, 0], "A0z")            # a = 0 mod 4: runs 1, 1, then (a/4 - 1) runs of 3
chain("T0", [1, 1, 1, 0], "A0m")
chain("T2", [1, 1, 1, 0], "P2")             # a = 2 mod 4: (a - 2)/4 runs of 3
opts_all = [LR[(c, e)] for c in ('k3', 'k5+') for e in (0, 1)]
opts_k1 = [LR[('k1', e)] for e in (0, 1)]
gen["A0z"] = sum((list(gen[x]) for x in opts_all + opts_k1 + ["T0.0"]), [])   # no 3-run yet: a = 4, k = 1 allowed
gen["A0m"] = sum((list(gen[x]) for x in opts_all + ["T0.0"]), [])
gen["P0"] = list(gen["A0.0"])
gen["P2"] = sum((list(gen[x]) for x in opts_all + ["T2.0"]), [])


def step_rs(buf, a, k):
    if len(buf) < 2: return None
    x, y = buf[0], buf[1]
    if (x, y) == (0, 1): return (buf[2:], a, inc_k(k), None)
    if (x, y) == (1, 1): return ((0,) + buf[2:], inc_a(a), k, None)
    if (x, y) == (0, 0): return ((1,) + buf[2:], inc_a(a), k, None)
    if len(buf) < 3: return None
    fin = (a, dec_k(k))
    if buf[2] == 1: return (buf[3:], 1, 1, fin)
    return ((1,) + buf[3:], 2, 0, fin)


def explore(init):
    seen = set(init); todo = list(init); edges = collections.defaultdict(list)
    while todo:
        st = todo.pop()
        g, buf, a, k = st
        r = step_rs(buf, a, k)
        if r is not None:
            nb, na, nk, fin = r
            succ = [((g, nb, na, nk), None if fin is None else fin)]
        else:
            succ = [((g2, buf + (cell,), a, k), None) for cell, g2 in gen[g]]
        for nxt, lab in succ:
            edges[st].append((nxt, lab))
            if nxt not in seen: seen.add(nxt); todo.append(nxt)
    return seen, edges


def sccs(nodes, edges):
    index, low, onst, stack, comp = {}, {}, set(), [], {}
    idx = c = 0
    for root in nodes:
        if root in index: continue
        work = [(root, 0)]
        while work:
            v, i = work.pop()
            if i == 0:
                index[v] = low[v] = idx; idx += 1; stack.append(v); onst.add(v)
            es = edges[v]; rec = False
            while i < len(es):
                w = es[i][0]; i += 1
                if w not in index:
                    work.append((v, i)); work.append((w, 0)); rec = True; break
                elif w in onst: low[v] = min(low[v], index[w])
            if rec: continue
            if low[v] == index[v]:
                while True:
                    w = stack.pop(); onst.discard(w); comp[w] = c
                    if w == v: break
                c += 1
            if work:
                u = work[-1][0]; low[u] = min(low[u], low[v])
    return comp



def run_check():
    avals = list(range(CAPA)) + [('B', 0), ('B', 1)]
    kvals = list(range(CAPK)) + [('B',)]
    init = [(g, buf, a, k) for g in ("P0", "P2") for buf in [(), (0,), (1,)] for a in avals for k in kvals]
    seen, edges = explore(init)
    comp = sccs(seen, edges)
    size = collections.Counter(comp.values())
    cyc = {v for v in seen if size[comp[v]] > 1 or any(w == v for w, _ in edges[v])}
    comps = sorted({comp[v] for v in cyc}, key=lambda c: -size[c])
    print(f"product states: {len(seen)}; cyclic components: {[size[c] for c in comps]}")
    after = set(cyc); todo = list(cyc)
    while todo:
        v = todo.pop()
        for w, _ in edges[v]:
            if w not in after: after.add(w); todo.append(w)
    for c in comps:
        labs = sorted({lab for v in seen if comp[v] == c for w, lab in edges[v] if lab is not None}, key=str)
        print(f"  component of {size[c]} states finishes: {labs}")
    bad = collections.Counter(lab for v in after for w, lab in edges[v] if lab is not None and not ok_piece(*lab))
    odd = all(isinstance(l[0], tuple) and l[0][1] == 1 or (not isinstance(l[0], tuple) and l[0] % 2) for l in bad)
    sys.setrecursionlimit(100000)
    memo = {}
    def longest(v):
        if v in cyc: return 0
        if v not in memo:
            memo[v] = max([longest(w) + (lab is not None) for w, lab in edges[v]] or [0])
        return memo[v]
    print(f"pieces finished outside I0 after a cycle: {sum(bad.values())} transitions, all with a odd: {odd}")
    print(f"most pieces finished before a cycle is entered: {max(longest(v) for v in init)}")


def validate(trials=3000, seed=3):
    import random, os
    sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
    from pairmap import left_sweep, right_sweep
    random.seed(seed)
    def absa(a): return a if a < CAPA else ('B', a % 2)
    def absk(k): return k if k < CAPK - 1 else ('B',)
    rej = mism = n = 0
    for _ in range(trials):
        pcs = []
        while len(pcs) < 25:
            a, k = 2 * random.randint(1, 25), random.randint(1, 20)
            if k in (2, 4) or (k == 1 and a != 4): continue
            pcs.append((a, k))
        cells = []
        for r in left_sweep(pcs): cells += [1] * r + [0]
        cur = {"P0" if pcs[0][0] % 4 == 0 else "P2"}
        for c in cells:
            cur = {g2 for g in cur for (b, g2) in gen[g] if b == c}
        if not cur: rej += 1
        out, _, _ = right_sweep(cells, 4, 3)
        buf, a, k, i, got = (), 4, 3, 0, []
        while True:
            r = step_rs(buf, a, k)
            if r is None:
                if i == len(cells): break
                buf += (cells[i],); i += 1; continue
            buf, a, k, fin = r
            if fin is not None: got.append(fin)
        want = [(absa(x), absk(y)) for x, y in out]
        m = min(len(got), len(want))   # the last piece at the end of the cells may be left unfinished
        n += m
        if got[:m] != want[:m] or len(want) - m > 1: mism += 1
    print(f"{trials} random I0 lists: rejected by the NFA {rej}; lists where the cut-off sweep differs: {mism} ({n} pieces)")


if __name__ == '__main__':
    validate() if sys.argv[1:] == ['validate'] else run_check()

"""One bad piece in the bulk of 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB, exhaustively (27 December 2026).

Same abstraction as py/bulkinv.py (an automaton for the cells that left_sweep makes, the rightward sweep run exactly
with its counters cut off), but the list of pieces in I0 may contain, once, a given bad piece D.  For each D the
program explores every list and every starting state of the sweep at a piece boundary, skips the first 2 finished
pieces (as bulkinv does), and reports every piece outside I0 with a even that the sweep can finish, and the largest
number of them on one list.

  python3 py/defects.py            the tables of the README sections "How the turns make (8, 1)" and "What one turn
                                   leaves": one bad piece, then two (in either order, anywhere in the list)
  python3 py/defects.py validate   compare with left_sweep / right_sweep of py/pairmap.py on random lists

Counters cut off as in bulkinv, but a exact below 16 (then ('B', parity)); k exact below 7 (then ('B',)).
Trust: our Python, exhaustive over the finite abstraction; not in Lean.
"""
import sys, os, collections
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bulkinv as B
B.CAPA = 16          # a exact below 16 here, so that (8, 1) and (12, 4) are told apart

DEFECTS = [(2, 1), (6, 1), (8, 1), (10, 1), (12, 1), (2, 2), (4, 2), (6, 2), (8, 2), (12, 2), (2, 4), (4, 4), (6, 4),
           (8, 4), (10, 4), (12, 4), (16, 4), (20, 4), (24, 4)]


def defect_cells(x, k, e):
    """the cells of piece (x, k) in the left sweep, from its own start; e = 1 iff the next piece has a = 2 mod 4"""
    cells = [1, 0, 1, 0] + [1, 1, 1, 0] * (x // 4 - 1) if x % 4 == 0 else [1, 1, 1, 0] * ((x - 2) // 4)
    return cells + [1] * (2 * k + 1 + 2 * e) + [0]


def build(seq):
    """generator over (state, flag): flag i after the first i bad pieces of seq"""
    g2 = collections.defaultdict(list)
    m = len(seq)
    for s, outs in list(B.gen.items()):
        for f in range(m + 1):
            g2[(s, f)] += [(c, (t, f)) for c, t in outs]
    for f, (x, k) in enumerate(seq):
        entry = ("P0", f) if x % 4 == 0 else ("P2", f)
        for e in (0, 1):
            cells = defect_cells(x, k, e)
            names = [(f"D{f}.{e}.{i}", f + 1) for i in range(len(cells))]
            end = (f"P{2 if e else 0}", f + 1)
            g2[entry].append((cells[0], names[1] if len(cells) > 1 else end))
            for i in range(1, len(cells)):
                g2[names[i]].append((cells[i], names[i + 1] if i + 1 < len(cells) else end))
    return g2


def is_bad(fin):
    a, k = fin
    a_odd = (a[1] == 1) if isinstance(a, tuple) else (a % 2 == 1)
    return not a_odd and not B.ok_piece(a, k)


def check(*seq):
    g2 = build(list(seq))
    avals = list(range(B.CAPA)) + [('B', 0), ('B', 1)]
    kvals = list(range(B.CAPK)) + [('B',)]
    init = [((g, 0), buf, a, kk, 0, 0) for g in ("P0", "P2") for buf in [(), (0,), (1,)] for a in avals for kk in kvals]
    seen = set(init); todo = list(init)
    kinds, most = collections.Counter(), 0
    while todo:
        g, buf, a, kk, idx, nb = todo.pop()
        r = B.step_rs(buf, a, kk)
        succ = []
        if r is not None:
            nbuf, na, nk, fin = r
            succ = [(g, nbuf, na, nk, fin)]
        else:
            succ = [(g3, buf + (c,), a, kk, None) for c, g3 in g2[g]]
        for g3, nbuf, na, nk, fin in succ:
            ni, nnb = idx, nb
            if fin is not None:
                if idx >= 2 and is_bad(fin):
                    kinds[fin] += 1
                    nnb = min(nb + 1, 4)
                ni = min(idx + 1, 2)
            most = max(most, nnb)
            st = (g3, nbuf, na, nk, ni, nnb)
            if st not in seen:
                seen.add(st); todo.append(st)
    return len(seen), sorted(kinds, key=str), most


def show(v):
    a, k = v
    if isinstance(a, tuple): a = f"big {'odd' if a[1] else 'even'}"
    if isinstance(k, tuple): k = "big"
    return f"({a}, {k})"


def main():
    print("bad piece | product states | pieces outside I0 (a even) that one round can finish | most on one list")
    for x, k in DEFECTS:
        n, kinds, most = check((x, k))
        print(f"({x}, {k}) | {n} | {', '.join(map(show, kinds)) or 'none'} | {most}")
    print()
    print("two bad pieces, in this order | product states | bad pieces one round can finish | most on one list")
    pairs = [(2, 1), (8, 1), (6, 4), (12, 4)]
    for d1 in pairs:
        for d2 in pairs:
            n, kinds, most = check(d1, d2)
            print(f"{show(d1)} then {show(d2)} | {n} | {', '.join(map(show, kinds)) or 'none'} | {most}")


def validate(trials=2000, seed=5):
    import random
    from pairmap import left_sweep, right_sweep
    rnd = random.Random(seed)
    bad_seen = collections.defaultdict(collections.Counter)
    for x, k in DEFECTS:
        _, kinds, _ = check((x, k))
        absk = set(kinds)
        for _ in range(trials):
            pcs = []
            while len(pcs) < 30:
                a, kk = 2 * rnd.randint(1, 15), rnd.randint(1, 12)
                if kk in (2, 4) or (kk == 1 and a != 4): continue
                pcs.append((a, kk))
            pcs[15] = (x, k)
            cells = []
            for r in left_sweep(pcs): cells += [1] * r + [0]
            try:
                out, _, _ = right_sweep(cells, 4, 3)
            except AssertionError:
                bad_seen[(x, k)]['model breaks (k = 0 finish)'] += 1
                continue
            for a, kk in out[2:-1]:
                if a % 2 == 0 and (kk in (0, 2, 4) or (kk == 1 and a != 4)):
                    v = (a if a < B.CAPA else ('B', a % 2), kk if kk < B.CAPK - 1 else ('B',))
                    bad_seen[(x, k)]['in the table' if v in absk else f'NOT in the table {v}'] += 1
        print(f"({x}, {k}): {dict(bad_seen[(x, k)])}")


if __name__ == '__main__':
    validate() if sys.argv[1:] == ['validate'] else main()

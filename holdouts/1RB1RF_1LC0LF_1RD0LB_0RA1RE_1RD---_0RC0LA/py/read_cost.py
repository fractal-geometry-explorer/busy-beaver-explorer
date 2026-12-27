#!/usr/bin/env python3
"""What each token of the old tape costs (lean/Cost.lean), and how often a cluster ends in 3.3 (lean/Ends.lean); 27 December 2026.

The margin is a lower bound, in units fixed by the table, for the carries left before the next overflow.  A token t after the class l
turns the margin X into 2^sl X - co.  While it stays at least 4, the old tape is used up in time.

    python3 read_cost.py margin A 16   # the margin along the first 120 tokens of each round of start A (or E): about 50 s
    python3 read_cost.py ends          # clusters that end in 3.3 against the a's, d's and F's of the tape before
    python3 read_cost.py near          # digits right behind a cluster (lean/Near.lean): real tapes and a made-up one, seconds
"""
import os, random, re, sys
from epoch_jump import word
from far_table import cp
from race_cert import START
from read_graph import cut
from tape_code import NAME, TOK, groups, round_, tau, tokens

LEAN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'lean', 'Cost.lean')
ORDER = 'WadwfgPF'
COT = [[int(x) for x in r.split(',')] for r in
       re.findall(r'\[([-0-9, ]+)\]', re.search(r'def coT.*', open(LEAN).read()).group(0))]
HEADS = {'awfwwf': 15, 'gff': 13}    # headA_ok, headG_ok


def nxt(l, t): return (1 if l >= 2 else 0) if t == 'W' else 3 if t == 'P' else 2


def sl(l, t):
    return (0 if t == 'P' else cp(*TOK[t])) + (l == 3 and t not in 'Wad') + (l == 2 and t == 'W')


def margin(T):
    """The least margin behind the head, the last one / 2^doublings, and the token where it falls below 4 (or None)."""
    h = next((h for h in HEADS if T.startswith(h)), None)
    if h is None:
        return None
    X = low = HEADS[h]; l = 2; s = 0; bad = None
    for i, t in enumerate(T[len(h):]):
        if t not in TOK:
            break
        X = (X << sl(l, t)) - COT[l][ORDER.index(t)]; s += sl(l, t); l = nxt(l, t); low = min(low, X)
        if X < 4 and bad is None:
            bad = len(h) + i
    return low, X / 2 ** s, bad


def ends(T): return len(re.findall('PW', T))
def digits(T): return sum(T.count(t) for t in 'adF')


def near(T):
    """`near` of lean/Near.lean: the digits right behind a cluster, and the F's."""
    k = n = 0
    for t in T:
        n += t == 'F' or (t == 'a' and k == 2) or (t == 'd' and k in (1, 3))
        k = (1 if k == 2 else 0) if t == 'W' else 3 if t == 'P' else 2
    return n


def near_table():
    """(digits right behind a cluster, all digits, clusters ending in 3.3) of whole tapes, runs of W's cut to 3."""
    from epoch_jump import Old, after_overflow, epoch, used_up
    def row(gs):
        T = ''.join(NAME.get((p, q), '?') * (min(m, 3) if (p, q) == (2, 2) else m) for p, q, m in gs[-2::-1])
        return near(T), digits(T), ends(T)
    real = []
    for name, gs, n in (('start A', word(START['A'][1]), 4), ('start E', word(START['E'][1]), 4),
                        ('made up', groups('wa' + 'W' * 10 + 'd' + 'W' * 9 + 'F' + 'W' * 10 + 'wFWWW'), 3)):
        y = Old([], []); out = [row(gs)] if n == 3 else []
        for _ in range(n):
            g, y = after_overflow(gs, y); _, gs, y = epoch(g, y)
            if n == 3:
                gs = cut(gs, 60)
            assert used_up(y); out.append(row(gs))
        print('%s: %s' % (name, out)); real += out if n == 4 else []
    print('real: %d of %d digits' % (sum(r[0] for r in real), sum(r[1] for r in real)))
    rnd = random.Random(3)
    return all(ends(tau(T + 'WWWw')) <= near(T) for T in (''.join(rnd.choice('WWWadwfgPF') for _ in range(rnd.randint(1, 30))) for _ in range(20000)))


def rounds(S, n):
    gs = word(START[S][1])
    for e in range(1, n + 1):
        gs, _ = round_(gs); T = tokens(gs, 120); m = margin(T); gs = cut(gs, 120)
        print('start %s, round %2d: %s' % (S, e, 'another far end' if m is None else 'least %d, last %.2f times 2^doublings%s' % (
            m[0], m[1], '' if m[2] is None else '; below 4 at token %d' % m[2])), flush=True)
    return True


def check():
    rnd = random.Random(5); n = most = bad = 0
    for _ in range(4000):
        T = ''.join(rnd.choice(rnd.choice(['WadwfgPF', 'WWWa', 'WdwP', 'wF', 'aW'])) for _ in range(rnd.randint(2, 60)))
        k = ends(tau(T)); n += 1; bad += k > digits(T); most = max(most, k / max(1, digits(T)))
    print('tau on %d random tapes: more P W than a, d, F in %d of them; largest ratio %.2f' % (n, bad, most))
    for S in 'AE':
        gs = word(START[S][1])
        for e in range(1, 13):
            T = tokens(gs, 60); gs, _ = round_(gs); A = tokens(gs, 400)[:len(tau(T))]; bad += ends(A) > digits(T)
            print('start %s, round %2d: clusters ending in 3.3: %d; a, d and F before: %d' % (S, e, ends(A), digits(T))); gs = cut(gs, 60)
    return not bad


if __name__ == '__main__':
    a = sys.argv[1:] or ['ends']
    good = rounds(a[1], int(a[2])) if a[0] == 'margin' else near_table() if a[0] == 'near' else check()
    print('OK' if good else 'FAILED')
    sys.exit(not good)

"""Do tapes with a long past still make the block fall?  (needs falls.py; python3 past.py patterns|chain|targets D|start SEED)

  patterns     Every new pair starts as a 1 and is changed only by visits.  The list of visits at a cut has to be one that
               the pairs on its left can answer and one that the pairs on its right can produce.  Prints the number of
               patterns of m visits left when both are asked for, m = 1, 2, ... (closed sets, no halt in them from m = 5 on).
  chain        runs two tapes that lose four words in a row after 4 and after 9 earlier rounds, on the machine itself.
  start SEED   a random tape of 6,000 pairs with a block of 40 words, as a start for fastround.c.
  targets D    lists of visits for four losses in a row with D rounds before them, for fallsearch.cpp: the rounds before
               are found by running the right part of the tape backwards (preds)."""
import sys, random
from falls import cell, histories, refine, rounds, blocks
D, B = 0, 1

def one_sided(m):
    """Windows (history of up to m - 1 visits, next visit) that a left side can answer; None if a halt is allowed."""
    nxt = {}
    def step(h, l): return (h + (l,))[-(m - 1):]
    def calls(q, y): return [(r, step(q, 2 * y + r)) for r in (0, 1) if 2 * y + r in nxt.get(q, ())]
    while True:
        seen = {((), 0, ()), ((), 1, ())}; st = list(seen); add = set()
        while st:
            q, c, h = st.pop()
            for x in (D, B):
                for r, p, d in cell(calls, q, c, x):
                    if r == 'halt': return None
                    if 2 * x + r not in nxt.get(h, ()): add.add((h, 2 * x + r))
                    s = (p, d, step(h, 2 * x + r))
                    if s not in seen: seen.add(s); st.append(s)
        if not add: return {(h, l) for h in nxt for l in nxt[h]}
        for h, l in add: nxt.setdefault(h, set()).add(l)

def two_sided(m):
    """The windows at the two kinds of cut (after the first and after the second pair that a round adds)."""
    XA = XB = one_sided(m)
    if XA is None: return None
    def step(h, l): return (h + (l,))[-(m - 1):]
    while True:
        X = (XA, XB); left = (set(), set()); right = (set(), set()); left[0].add(((), 0)); right[0].add(((), 0))
        for kind in (0, 1):
            lb, rb = 1 - kind, kind
            s = ((), 1, ()) if kind == 0 else ((0,), 1, ()); seen = {s}; st = [s]
            def calls(s, y):
                q, used = s
                return [(r, (step(q, 2 * y + r), used + ((q, 2 * y + r),))) for r in (0, 1) if (q, 2 * y + r) in X[lb]]
            while st:
                q, c, h = st.pop()
                for x in (D, B):
                    for r, p, d in cell(calls, (q, ()), c, x):
                        if r == 'halt':
                            if (h, 2 * x) in X[rb] or (h, 2 * x + 1) in X[rb]: return None
                            continue
                        if (h, 2 * x + r) not in X[rb]: continue
                        right[rb].add((h, 2 * x + r)); left[lb].update(p[1]); s = (p[0], d, step(h, 2 * x + r))
                        if s not in seen: seen.add(s); st.append(s)
        new = (left[0] & right[0], left[1] & right[1])
        if new == X: return new
        XA, XB = new

def before(tr, c, end, T):
    """Lists of visits u to the left with which a pair c answers the list tr and ends as `end`."""
    out = [((0, ()), c)]
    def calls(s, y): return [(r, (T[s[0]][2 * y + r], s[1] + (2 * y + r,))) for r in (0, 1) if T[s[0]][2 * y + r] >= 0]
    for l in tr: out = [(p, d) for s, c in out for r, p, d in cell(calls, s, c, l >> 1) if r == (l & 1)]
    return {s[1] for s, d in out if d == end}

def preds(w, T):
    """All (right part w of the tape one round earlier, visits at its left border in that round)."""
    out, st = [], [(u, len(w) - 2, ()) for u in before((0,), 1, w[-2], T)]
    while st:
        tr, i, suf = st.pop()
        if not tr or i == 0: out.append((w[:i] + suf, tr)); continue
        for c in (0, 1): st += [(u, i - 1, (c,) + suf) for u in before(tr, c, w[i - 1], T)]
    return out

def targets(depth, most=6000):
    T = histories(5)[1]
    for _ in range(6): T = refine(T)
    win = {h + (l,) for h, l in two_sided(8)[1]}
    fac = {f[i:j] for f in win for i in range(len(f)) for j in range(i + 1, len(f) + 1)}
    def ok(t):
        q = 0
        for l in t:
            q = T[q][l]
            if q < 0: return False
        return all(t[i:i + 8] in fac for i in range(max(1, len(t) - 7)))
    S = {(0, (), ())}
    for _ in range(4): S = {(q2, v, t + t2) for q, u, t in S for q2, v, dk, t2 in rounds(T, q, u, 24) if dk == -1 and ok(t + t2)}
    lay = {((0, 0, 1, 1) * (depth + 8), t) for q, u, t in S}; random.seed(1); known = {}
    for _ in range(depth):
        new = set()
        for w, t in lay:
            if w not in known: known[w] = preds(w, T)
            new |= {(v, p + t) for v, p in known[w] if ok(p + t)}
        lay = set(sorted(new, key=lambda x: (len(x[1]), x))[:most // 2]) | set(random.sample(sorted(new), min(len(new), most // 2)))
    print(len(T))
    for r in T: print(*r)
    for t in sorted({t for _, t in lay}): print(''.join(map(str, t)))

if __name__ == '__main__':
    cmd = sys.argv[1]
    if cmd == 'patterns':
        for m in range(5, 10):
            XA, XB = two_sided(m)
            print('m =', m, 'patterns of 1..m visits:', *[len({(h + (l,))[-k:] for h, l in XB if len(h) >= k - 1}) for k in range(1, m + 1)])
    elif cmd == 'chain':
        for d, left, right in ((4, '00001000000010001100010001010100010000110000110001', '0111101100110011001100110011001100110011'),
                               (9, '0010100010001000100011001010000100001010010001000000101000100000010101010000010101010000101011001011001010100010101010110000001010100000100010110000101000010',
                                '10101100110011001100110011001100110011001100110011')):
            print(d, 'rounds before; pairs', len(left + right), *blocks(left + right, 0, d + 5))
    elif cmd == 'start':
        random.seed(int(sys.argv[2])); print(''.join(random.choice('01') for _ in range(5999)) + '1 (40)')
    else: targets(int(sys.argv[2]))

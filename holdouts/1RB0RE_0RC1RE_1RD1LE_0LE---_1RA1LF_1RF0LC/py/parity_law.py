"""The parity law of the wall words (observed, trusted computation).

On the words the machine reaches, the gap after wall i has the parity of the two walls around it:

    g_i = s_i + s_(i+1)   (mod 2),   and the lowest gap a0 is always even.

A place where this fails is a *defect*.  Under the law the gap in front of a pair returned in normal mode (the only
place where the word map of lean/Visit.lean can fail on a gap) is odd, hence at least 1, so the map is defined there.
This script follows the map from the three starts of the table (A, E, C; see lean/Kin.lean) and prints

  * how many words have 0, 1, 2, ... defects, and whether a0 is ever odd;
  * every gap in front of a pair returned in normal mode, with its parity;
  * the defect episodes (runs of visits with a defect): start, length, visits with a pair inside.

usage: python3 py/parity_law.py [VISITS]     (default 200000; about 5 minutes for each start)
"""
import sys
from collections import Counter
import word_twin as W

STARTS = [('A', (0, [(0, 2), (1, 1)])), ('E', (0, [(0, 4), (1, 1)])), ('C', (0, [(0, 1), (1, 1)]))]


def defects(ws):
    return [i for i in range(len(ws) - 1) if (ws[i][1] + ws[i][0] + ws[i + 1][0]) % 2]


def front_gaps(ws):
    """Gaps of the items returned right after a pair in normal mode (the result needs them at least 1)."""
    its, t = W.parse(ws)
    out = []
    r, _ = W.resT(t)
    for i in range(len(its) - 1, -1, -1):
        if r['pmin'] == 1:
            out.append(its[i][1])
        r, _ = W.res(its[i:], t)
    return out, sum(1 for k, _ in its if k == 'pair') + (t[0] == 'pt')


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 200000
    for name, w in STARTS:
        nd = Counter(); odd_a0 = 0; gaps = Counter(); eps = []; cur = None
        for k in range(n):
            a0, ws = w
            odd_a0 += a0 % 2
            d = defects(ws); nd[len(d)] += 1
            fg, p = front_gaps(ws)
            for x in fg:
                gaps[x] += 1
            if d and cur is None:
                cur = [k, 0, 0]
            if cur is not None:
                if d:
                    cur[1] += 1; cur[2] += p > 0
                else:
                    eps.append(tuple(cur)); cur = None
            v = W.lean_visit(*w)
            if v is None:
                print(name, 'map undefined at visit', k, w); break
            w = (v[1][0], W.trim(v[1][1]))
        print(f'start {name}: {n} visits; a0 odd {odd_a0} times; words by number of defects {sorted(nd.items())}')
        print(f'  front gaps {sorted(gaps.items())}; even ones: {sum(c for x, c in gaps.items() if x % 2 == 0)}')
        print(f'  {len(eps)} defect episodes; lengths {sorted(Counter(e[1] for e in eps).items())}; '
              f'with a pair inside: {[e for e in eps if e[2]]}')


if __name__ == '__main__':
    main()

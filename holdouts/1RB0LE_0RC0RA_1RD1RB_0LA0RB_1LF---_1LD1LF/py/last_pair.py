"""1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: the rule for the last pair of units, checked against the run.

Uses the snapshots of trail.py that are lists of units (01)^k 0.  Such a list ends `... a b x 15`.  Rule, from
one such snapshot to the next:
  b > 3:  the pair becomes (a - 1, b - 3) if a is a multiple of 3, else (a - 3, b - 3);  x becomes x - 3.
  b = 3:  the pair is taken in:  x becomes x - 3 + (a - 3) if a is a multiple of 3, else x - 3 + (a - 5).
Prints how often each case agrees, the pairs taken in, and x at every eighth snapshot.

    python3 last_pair.py [STEPS]      (default 2e7: 133 snapshot pairs, about 1 minute)
"""
import sys
from collections import Counter
import trail

if __name__ == '__main__':
    S = trail.snapshots(int(float(sys.argv[1])) if len(sys.argv) > 1 else 2 * 10 ** 7)
    U = [u for u in (trail.units(s[3]) for s in S) if u and len(u) >= 6][10:]
    res = Counter(); taken = Counter()
    for u, v in zip(U, U[1:]):
        a, b, x = u[-4], u[-3], u[-2]
        if b > 3:
            ok = (v[-4], v[-3], v[-2]) == (a - 1 if a % 3 == 0 else a - 3, b - 3, x - 3); kind = 'hit'
        else:
            ok = v[-2] == x - 3 + (a - 3 if a % 3 == 0 else a - 5); kind = 'taken in'; taken[(a, b)] += 1
        res[kind + (' ok' if ok else ' WRONG')] += 1
    print(dict(res)); print('pairs taken in:', sorted(taken.items()))
    print('last unit always 15:', all(u[-1] == 15 for u in U), '; x at every eighth snapshot:', [u[-2] for u in U][::8])

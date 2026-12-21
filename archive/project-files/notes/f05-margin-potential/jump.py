"""Shallow-prefix accelerator for an F05 machine (trusted computation, not a proof).

From a left-end block list, alternate:
  exact:  run the exact map (fastdeep) one left-end event at a time;
  jump:   when for K consecutive events every block 1..n-2 changed by exactly -18*5^(i-1) (a clean left-end round),
          apply r more such rounds at once, r chosen so that every block 1..n-2 stays above SAFE rounds' worth;
          the blocks after n-2 (the tail) are dropped, because births there cannot be extrapolated.
Dropping the tail makes the deep end of the list wrong.  `trust` is the number of leading blocks still known to be
the real run's: it starts at len(list) - DROPMARGIN, loses TAILPEN at each drop of the tail and 2 for every merge (a
list that got shorter in the trusted part).  Everything reported is restricted to the trusted prefix.
"""
import sys
sys.path.insert(0, "/mnt/project-files/notes/f05-margin-potential")
from lib import run_from, fa_of
K = 3; SAFE = 4; DROP = 6

def rate(i): return 18 * 5 ** (i - 1)

def clean_round(a, b, T):
    """b is a after one clean left-end round on blocks 1..T-1 (b0 the same)"""
    if min(len(a), len(b)) < T or a[0] != b[0]: return False
    return all(a[i] - b[i] == rate(i) for i in range(1, T))

class Jumper:
    def __init__(self, m, blocks, trust):
        self.fa = fa_of(m); self.l = list(blocks); self.trust = trust; self.event = 0; self.hist = []
        self.log = []      # (event, kind, info)
    def exact(self):
        out, r, h = run_from(self.fa, self.l, 1)
        if r == "halt":
            return "halt"
        n = out[0]
        # merges inside the trusted prefix: first index where the lists stop matching a clean round
        a = self.l
        T = self.trust
        if not clean_round(a, n, T):
            j = next((i for i in range(1, min(len(a), len(n), T)) if a[i] - n[i] != rate(i)), min(len(a), len(n), T))
            if j < T:
                self.log.append((self.event + 1, "change", j, a[max(0, j - 2):j + 3], n[max(0, j - 2):j + 3]))
                self.trust -= 3
        self.l = n; self.event += 1
        self.hist.append(n)
        return "ok"
    def try_jump(self):
        H = self.hist[-(K + 1):]
        if len(H) < K + 1: return 0
        T = self.trust
        if not all(clean_round(H[i], H[i + 1], T) for i in range(K)): return 0
        l = self.l; n = min(len(l), T + DROP)
        r = min(l[i] // rate(i) for i in range(1, n - 1)) - SAFE
        if r < 5: return 0
        self.l = [l[0]] + [l[i] - r * rate(i) for i in range(1, n - 1)] + [l[n - 1]]
        self.event += r; self.hist = []
        return r
    def step(self):
        r = self.try_jump()
        if r: return "jump", r
        return self.exact(), 0

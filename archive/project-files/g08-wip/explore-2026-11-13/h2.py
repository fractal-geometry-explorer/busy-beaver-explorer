"""Exploring simulator, version 2: alignment-free forms (rle.py) on bbtools.macro, two levels of linear jumps,
canonical regime states, and synthetic starts.  Heuristic (unproved): for finding structure only.

Assumptions made by a jump (recorded here so that a later proof must discharge them):
  A1  four consecutive periods of p samples with equal keys, equal count increments d and equal second difference of
      the step counts are taken to continue while every long run keeps at least (MINB+4) blocks + 3|d| copies;
  A2  the step count of the j-th further period is s1 + j*D (D the second difference).
"""
import sys
from math import gcd
sys.path.insert(0, "/home/user/busy-beaver-explorer/tools/py")
sys.path.insert(0, "/tmp/claude-0/tools")
from bbtools.macro import MacroRun
from bbtools.machine import STATES
import rle
P = 30

class Snap:
    __slots__ = ("key", "big", "steps", "els", "lw")
    def __init__(self, run):
        L, R = rle.form(run)
        els = [e for e in L] + [None] + [e for e in R]
        self.key = (run.state, run.dir) + tuple(None if e is None else (e[0], e[1]) for e in els)
        rs = [e for e in els if e is not None and e[0] == 'R']
        self.big = tuple(e[2] for e in rs); self.els = rs; self.lw = tuple(len(e[1]) for e in rs)
        self.steps = run.steps

def show(key, big=None, exact=None):
    out = []; i = 0
    for e in key[2:]:
        if e is None: out.append(STATES[key[0]] + ("<" if key[1] == -1 else ">")); continue
        w = "".join(map(str, e[1]))
        if e[0] == 'L': out.append(w)
        else:
            c = "n%d" % i
            if exact is not None and exact[i] is not None: c = "%d!" % exact[i]
            elif big is not None: c = str(big[i])
            out.append("(%s)^%s" % (w, c)); i += 1
    return " ".join(out)

def detect(h):
    n = len(h)
    for p in range(1, P + 1):
        if n < 3 * p + 1: break
        a, b, c, d = h[-1], h[-1 - p], h[-1 - 2 * p], h[-1 - 3 * p]
        if not (a.key == b.key == c.key == d.key): continue
        if any(h[-1 - i].key != h[-1 - i - p].key or h[-1 - i - p].key != h[-1 - i - 2 * p].key for i in range(p)): continue
        d1 = tuple(x - y for x, y in zip(a.big, b.big))
        if d1 != tuple(x - y for x, y in zip(b.big, c.big)) or d1 != tuple(x - y for x, y in zip(c.big, d.big)) or not any(d1): continue
        s1, s2, s3 = a.steps - b.steps, b.steps - c.steps, c.steps - d.steps
        if s1 - s2 != s2 - s3: continue
        return p, d1, s1, s1 - s2
    return None

def room(snap, d, kb):
    ks = [(c * lw - (rle.MINB + 4) * kb - 3 * (-dd) * lw) // ((-dd) * lw) for c, dd, lw in zip(snap.big, d, snap.lw) if dd < 0]
    return min(ks) if ks else None

def gran(snap, d, kb):
    g = 1
    for dd, lw in zip(d, snap.lw):
        if dd:
            q = kb // gcd(kb, abs(dd) * lw); g = g * q // gcd(g, q)
    return g

def apply(run, snap, d, k, s1, D, kb):
    for e, dd, lw in zip(snap.els, d, snap.lw):
        if dd:
            assert (k * dd * lw) % kb == 0
            e[3][1] += k * dd * lw // kb
            assert e[3][1] >= 1
    run.steps += k * s1 + D * k * (k + 1) // 2

class H:
    def __init__(self, m, k):
        self.run = MacroRun(m, k); self.kb = k; self.h0 = []; self.h1 = []; self.left = True
    def at_end(self):
        r = self.run
        return (r.dir == -1 and len(r.left) == 1) if self.left else (r.dir == 1 and len(r.right) == 1)
    def sample_step(self):
        r = self.run
        while True:
            d = r.dir
            if not r.step(): return False
            if self.at_end():
                self.h0 = []; return True
            if r.dir != d:
                self.h0.append(Snap(r))
                if len(self.h0) > 4 * 6 + 2: self.h0.pop(0)
                self.jump0()
    def jump0(self):
        h = self.h0; save = globals()["P"]
        globals()["P"] = 6; det = detect(h); globals()["P"] = save
        if not det: return
        p, d, s1, D = det
        k = room(h[-1], d, self.kb)
        if k is None or k < 1: return
        g = gran(h[-1], d, self.kb); k -= k % g
        if k < 1: return
        apply(self.run, h[-1], d, k, s1, D, self.kb); self.h0 = []
    def next_state(self, maxsamples=10**7):
        """to the next canonical regime state: (key, exact, p, d), big, steps  or ("HALT"/"GROWS", ...) or None"""
        ns = 0
        while ns < maxsamples:
            if not self.sample_step(): return ("HALT", self.run.steps)
            ns += 1
            self.h1.append(Snap(self.run))
            if len(self.h1) > 4 * P + 2: self.h1.pop(0)
            det = detect(self.h1)
            if not det: continue
            p, d, s1, D = det
            last = self.h1[-1]
            cank = min((self.h1[-1 - i].key for i in range(p)), key=repr)
            k = room(last, d, self.kb)
            if k is None: return ("GROWS", self.run.steps, show(last.key, last.big))
            g = gran(last, d, self.kb)
            k = (k - 1) - (k - 1) % g
            if k >= 1: apply(self.run, last, d, k, s1, D, self.kb)
            cur = Snap(self.run)
            for _ in range((g + 3) * p + 2):
                if cur.key == cank and len(cur.big) == len(d):
                    rm = room(cur, d, self.kb)
                    if rm is not None and rm <= 0:
                        self.h1 = []
                        exact = tuple(c if dd < 0 and (c - abs(dd)) * lw < (rle.MINB + 4) * self.kb + 3 * abs(dd) * lw else None
                                      for c, dd, lw in zip(cur.big, d, cur.lw))
                        return ((cank, exact, p, d), cur.big, self.run.steps)
                if not self.sample_step(): return ("HALT", self.run.steps)
                cur = Snap(self.run)
            self.h1 = []
        return None

def make(m, kb, ckey, big, left=True):
    """a simulator started on the configuration (key, big counts)"""
    cank = ckey[0]
    h = H(m, kb); h.left = left; r = h.run
    r.state, r.dir = cank[0], cank[1]
    sides = [[], []]; s = 0; i = 0
    for e in cank[2:]:
        if e is None: s = 1; continue
        if e[0] == 'L': sides[s].extend(e[1])
        else: sides[s].extend(e[1] * big[i]); i += 1
    L, R = sides
    L = [0] * ((-len(L)) % kb) + L; R = R + [0] * ((-len(R)) % kb)
    def blocks(c):
        out = []
        for j in range(0, len(c), kb):
            b = tuple(c[j:j + kb])
            if out and out[-1][0] == b: out[-1][1] += 1
            else: out.append([b, 1])
        return out
    r.left = [r.left[0]] + blocks(L)
    r.right = [r.right[0]] + list(reversed(blocks(R)))
    return h

if __name__ == "__main__":
    m, k, mx = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    h = H(m, k); h.left = "-r" not in sys.argv; seen = {}; n = 0
    while h.run.steps < mx:
        r = h.next_state()
        if r is None or isinstance(r[0], str): print(r); break
        key, big, steps = r; n += 1
        if key not in seen:
            seen[key] = len(seen)
            print("new key %d at state %d, step %.3e: %s  p=%d d=%s" % (seen[key], n, steps, show(key[0], big, key[1])[:300], key[2], key[3]), flush=True)
    print("states", n, "keys", len(seen), "steps %.3e" % h.run.steps)

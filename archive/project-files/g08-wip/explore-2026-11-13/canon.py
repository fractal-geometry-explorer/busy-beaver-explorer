"""Canonical macro states on top of hacc: the run as a sequence of (key, big counts), one per regime.
A regime = a cycle of p left-end samples whose big counts move linearly. Its canonical state is the sample at the
cycle's canonical phase (smallest detection key) from which no further whole cycle fits above the thresholds
T_i = SMALL + 3|d_i|.  usage: python3 canon.py MACHINE K MAXSTEPS"""
import sys
sys.path.insert(0, "/home/user/busy-beaver-explorer/tools/py")
import hacc
from hacc import snap, SMALL, P, show

def keyord(k):
    return repr(k)

class C(hacc.H):
    def detect(self):
        h = self.h1; n = len(h)
        for p in range(1, P + 1):
            if n < 3 * p + 1: break
            a, b, c, d = h[-1], h[-1 - p], h[-1 - 2 * p], h[-1 - 3 * p]
            if not (a[0] == b[0] == c[0] == d[0]): continue
            if any(h[-1 - i][0] != h[-1 - i - p][0] or h[-1 - i - p][0] != h[-1 - i - 2 * p][0] for i in range(p)): continue
            d1 = tuple(x - y for x, y in zip(a[1], b[1])); d2 = tuple(x - y for x, y in zip(b[1], c[1])); d3 = tuple(x - y for x, y in zip(c[1], d[1]))
            if d1 != d2 or d2 != d3 or not any(d1): continue
            s1, s2, s3 = a[2] - b[2], b[2] - c[2], c[2] - d[2]
            if s1 - s2 != s2 - s3: continue
            return p, d1, s1, s1 - s2
        return None
    def room(self, big, d):
        ks = [(cnt - SMALL - 3 * (-dd)) // (-dd) for cnt, dd in zip(big, d) if dd < 0]
        return min(ks) if ks else None
    def next_state(self, maxsamples=10**7):
        """run to the next canonical state; returns (key, big, steps, (p, d)) or None (halt / none found)"""
        ns = 0
        while ns < maxsamples:
            if not self.sample_step(): return ("HALT", self.run.steps)
            ns += 1
            self.h1.append(snap(self.run))
            if len(self.h1) > 4 * P + 2: self.h1.pop(0)
            det = self.detect()
            if not det: continue
            p, d, s1, D = det
            keys = [self.h1[-1 - i][0] for i in range(p)]
            cank = min(keys, key=keyord)
            k = self.room(self.h1[-1][1], d)
            if k is None: return ("GROWS", self.run.steps, show(self.run))
            if k >= 2:
                k -= 1
                i = 0; r = self.run
                for e in r.left[1:] + list(reversed(r.right[1:])):
                    if e[1] >= SMALL:
                        e[1] += k * d[i]; i += 1
                r.steps += k * s1 + D * k * (k + 1) // 2
                self.h1 = [(kk, tuple(x + k * dd for x, dd in zip(b, d)), 0) for kk, b, _ in self.h1[-p:]]
                # steps in history are now stale; rebuild by walking p samples below
            # walk forward to the canonical phase with no room left
            for _ in range(3 * p + 2):
                cur = snap(self.run)
                # big vector layout must match d: same key shape as detection
                if cur[0] == cank and len(cur[1]) == len(d) and self.room(cur[1], d) is not None and self.room(cur[1], d) <= 0:
                    self.h1 = []
                    exact = tuple(c if dd < 0 and c < SMALL + 4 * (-dd) else None for c, dd in zip(cur[1], d))
                    return ((cank, exact, p, d), cur[1], self.run.steps)
                if not self.sample_step(): return ("HALT", self.run.steps)
            self.h1 = []
            continue
        return None

def fmt(key, big):
    cank, exact, p, d = key
    out = []; i = 0
    for e in cank[1:]:
        if e is None: out.append(hacc.STATES[cank[0]] + "<"); continue
        w = "".join(map(str, e[0]))
        if e[1] == -1:
            out.append("(%s)^%s" % (w, "%d!" % exact[i] if exact[i] is not None else "n%d" % i)); i += 1
        else: out.append(w if e[1] == 1 else "%s^%d" % (w, e[1]))
    return " ".join(out) + "  d=%s" % (d,)

if __name__ == "__main__":
    m, k, mx = sys.argv[1], int(sys.argv[2]), float(sys.argv[3])
    c = C(m, k); seen = {}
    n = 0
    while c.run.steps < mx:
        r = c.next_state()
        if r is None or isinstance(r[0], str): print(r); break
        key, big, steps = r; n += 1
        if key not in seen:
            seen[key] = len(seen); print("new key %d at state %d, step %.3e: %s" % (seen[key], n, steps, fmt(key, big)[:260]), flush=True)
    print("states", n, "keys", len(seen), "steps %.3e" % c.run.steps)

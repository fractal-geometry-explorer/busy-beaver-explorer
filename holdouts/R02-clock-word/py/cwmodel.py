"""The phase map of `tools/lean/TM/ClockPhase.lean` (`next`, `orb`), computed exactly.

A tick start is `l Y> J(j) w` (l the cells left of the head, nearest first; blank beyond both ends; lists are kept
without trailing zeros, which changes none of the functions below).  One step of the map:

  * ticks j, j+1, ... as long as there are g zeros on the left (or blank tape) and the 2^k P-steps of the tick all
    come back (P^(2^k) is `clock.Clock.Q`, memoised; one P is the same checked run as `prun` of the Lean file);
  * if a tick K fails after R < 2^K P-steps: jump to its stack, `PL ++ stk(K, R) ++ rest-of-l`, `PR ++ w_R`, state Z;
  * if the zeros run out: `l` without the eaten zeros, `J(j+n) w_n`, state Y;
  * then a plain run, cell by cell, to the first tick start after at least one step (`xrun`), or a halt.

usage:
  python3 cwmodel.py MACHINE orbit N          N steps of the orbit, one line per step
  python3 cwmodel.py MACHINE check LOG10      compare the tick starts at blank tape with clock.py's visits
"""
import sys
import os
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import clockx  # noqa: E402  (registers the derived machines in clock.py)
import clock   # noqa: E402

sys.setrecursionlimit(100000)


class Model:
    def __init__(self, m, cap=10 ** 9):
        c = self.c = clock.Clock(m)
        self.m = m
        self.banded, c.nested = clock.MODES.get(m, (False, False))
        A, s, Bp, PR, pz = clock.sweep_spec(m)
        self.Y, self.Z, self.g = c.Y, c.Z, c.g
        self.pre = [] if c.h else [0]
        self.b = c.B0
        self.PL = list(reversed([0] * pz + list(Bp)))
        self.PR = list(PR)
        self.C = [0] * (s - pz) + list(reversed(A))
        self.T = c.T
        self.cap = cap
        self.stats = {"xsteps": 0}

    # ---- J and parsing ----
    def jc(self, j):
        return self.pre + [1] * (self.b + self.g * j) + [0]

    def parse(self, r, i0=0):
        """parseStd on r[i0:] (blank beyond): (j, index of w) or None."""
        i = i0
        for x in self.pre:
            y = r[i] if i < len(r) else 0
            if y != x:
                return None
            i += 1
        n = 0
        while i < len(r) and r[i] == 1:
            n += 1
            i += 1
        if n < self.b or n % self.g != self.b % self.g:
            return None
        return (n - self.b) // self.g, i + 1

    # ---- P-steps ----
    def Pk(self, k, w):
        """P^(2^k)(w): (w', cost) or None (some P-step does not come back)."""
        res = self.c.Q(k, bytes(w))
        if res[0] == "abn":
            return None
        pre, r, cost = res
        w = bytes(w)
        return (pre + w[r:]).rstrip(b"\0"), cost

    # ---- stack ----
    def stk(self, j, R):
        g, C = self.g, self.C
        if R == 0:
            return [0] * (g * j) + C
        i = R.bit_length() - 1
        return self.stk(i, R - 2 ** i) + [0] * (g * (j - i - 1)) + C

    @staticmethod
    def lz(l):
        n = 0
        while n < len(l) and l[n] == 0:
            n += 1
        return n

    # ---- one step of the map ----
    def next(self, l, j, w):
        """Returns (kind, info, outcome) with outcome ('ts', l, j, w) / ('halt',) / ('fail', why) / ('forever',)."""
        g = self.g
        allz = not any(l)
        n = None if allz else self.lz(l) // g
        t = 0
        W = bytes(w)
        info = {"j": j}
        tick_steps = 0
        while n is None or t < n:
            r = self.Pk(j + t, W)
            if r is None:
                break
            W = r[0]
            tick_steps += r[1] + g * (2 ** (j + t) - 1)
            t += 1
            if n is None and t > 100000:
                return "forever?", info, ("fail", "no failing tick in 100000 ticks")
        else:
            # every possible tick done: the zeros ran out
            info.update(ticks=t, tick_steps=tick_steps)
            ll = list(l[g * n:])
            out = self.xrun(ll, self.jc(j + n) + list(W), self.Y)
            return "zeros", info, out
        K = j + t
        # R: the P-steps of tick K that come back (greedy over powers of two)
        R = 0
        cur = W
        for i in range(K - 1, -1, -1):
            r = self.Pk(i, cur)
            if r is not None:
                cur = r[0]
                R += 2 ** i
        info.update(ticks=t, K=K, R=R, tick_steps=tick_steps)
        ll = self.PL + self.stk(K, R) + list(l[g * (t + 1):])
        out = self.xrun(ll, self.PR + list(cur), self.Z)
        return "stack", info, out

    # ---- plain run ----
    def xrun(self, l, r, q):
        """Cell by cell from `l q> r`, stopping at the first tick start after at least one step."""
        T, Y, g = self.T, self.Y, self.g
        pad = 64
        tp = bytearray(pad) + bytearray(reversed(l)) + bytearray(r) + bytearray(pad)
        pos = pad + len(l)
        ones_left = sum(l)
        st = q
        steps = 0
        while True:
            tr = T[(st, tp[pos])]
            if tr is None:
                self.stats["xsteps"] += steps
                return ("halt", steps, bytes(tp), pos)
            wr, d, s = tr
            tp[pos] = wr
            if d == 1:
                ones_left += wr
                pos += 1
                if pos >= len(tp) - 2:
                    tp += bytearray(len(tp))
            else:
                pos -= 1
                ones_left -= tp[pos]
                if pos < 2:
                    tp = bytearray(len(tp)) + tp
                    pos += len(tp) // 2
            st = s
            steps += 1
            if steps > self.cap:
                self.stats["xsteps"] += steps
                return ("fail", "plain run longer than cap")
            if st == Y and (ones_left == 0 or not any(tp[pos - g:pos])):
                p = self.parse(tp, pos)
                if p is not None:
                    jj, iw = p
                    lo = 0
                    while lo < pos and tp[lo] == 0:
                        lo += 1
                    lft = list(reversed(tp[lo:pos]))
                    w = bytes(tp[iw:]).rstrip(b"\0") if iw < len(tp) else b""
                    self.stats["xsteps"] += steps
                    return ("ts", lft, jj, w, steps)

    def start(self):
        return self.xrun([], [], 0)


def fmt(l, j, w, width=60):
    ls = "".join(map(str, reversed(l)))
    ws = "".join(map(str, w))
    return f"[{len(l)}]{ls[-width:]} J({j}) [{len(w)}]{ws[:width]}"


def orbit(m, N, out=sys.stdout, width=60):
    M = Model(m)
    o = M.start()
    print("start", o[0], *(o[2:3] if o[0] == "ts" else []), file=out)
    for i in range(N):
        if o[0] != "ts":
            print(i, "END", o[:2], file=out)
            return o
        _, l, j, w, _ = o
        kind, info, o = M.next(l, j, w)
        desc = o[0] if o[0] != "ts" else fmt(o[1], o[2], o[3], width)
        print(i, kind, info, "plain", o[-1] if o[0] == "ts" else "", desc, file=out, flush=True)
    return o


if __name__ == "__main__":
    m, cmd = sys.argv[1], sys.argv[2]
    if cmd == "orbit":
        orbit(m, int(float(sys.argv[3])))


def check(m, log10, verbose=False):
    """The tick starts with blank tape on the left, in order, against the visits of clock.py's accelerated run (the
    same word; the block of the visit against j)."""
    M = Model(m)
    o = M.start()
    blanks = []
    steps = 0
    h = clock.Hybrid(m)
    vis = list(h.visits(10 ** int(log10)))
    vi = 0
    matched = 0
    unmatched = 0
    rel = set()
    kinds = {}
    while o[0] == "ts":
        _, l, j, w, _ = o
        if not any(l):
            # find this word among the coming visits (a start that is not a visit is counted and skipped)
            for k in range(vi, len(vis)):
                v = vis[k]
                if v[0] == "HALT":
                    print("hybrid HALT"); return
                if bytes(v[2]) == bytes(w):
                    rel.add(v[1] - (M.b + M.g * j))
                    matched += 1
                    vi = k + 1
                    if verbose:
                        print("match", clock.sci(v[0]), "L", v[1], "j", j, "|w|", len(w))
                    break
            else:
                if vi >= len(vis) - 1 or unmatched >= 3:
                    print("visits ended; matched", matched, "unmatched", unmatched, "steps", steps, "offsets", rel)
                    return
                unmatched += 1
                if verbose:
                    print("no visit for the start j", j, "|w|", len(w))
        kind, info, o = M.next(l, j, w)
        kinds[kind] = kinds.get(kind, 0) + 1
        steps += 1
    print("orbit ended", o[:2], "after", steps)


if __name__ == "__main__" and sys.argv[2] == "check":
    check(sys.argv[1], float(sys.argv[3]), len(sys.argv) > 4)


def deep(m, N, log10stop, out):
    """Follow the orbit for N steps or until the lower bound on the machine's steps passes 10^log10stop.  One line
    per step: index, kind, K, R (failed tick), ticks done, plain-run steps, |l|, j, |w|, log10 of the steps so far
    (a lower bound: complete ticks and plain runs; the partial tick before a stack is not counted)."""
    import math
    M = Model(m)
    o = M.start()
    T = o[-1] if o[0] == "ts" else 0
    stop = 10 ** int(log10stop)
    i = 0
    with open(out, "w") as f:
        while o[0] == "ts" and i < N and T < stop:
            _, l, j, w, _ = o
            kind, info, o = M.next(l, j, w)
            T += info.get("tick_steps", 0)
            if o[0] == "ts":
                T += o[-1]
                f.write(f"{i} {kind[0]} {info.get('K', '-')} {info.get('R', '-')} {info['ticks']} {o[-1]} "
                        f"{len(o[1])} {o[2]} {len(o[3])} {math.log10(T):.2f}\n")
            else:
                f.write(f"{i} {kind[0]} {info.get('K', '-')} {info.get('R', '-')} {info['ticks']} END {o[0]} {o[1] if len(o) > 1 else ''}\n")
            i += 1
            f.flush()
    return o, i, T


if __name__ == "__main__" and sys.argv[2] == "deep":
    o, i, T = deep(sys.argv[1], int(float(sys.argv[3])), float(sys.argv[4]), sys.argv[5])
    print("stopped:", o[0], "steps", i, "log10 T >=", len(str(T)) - 1)

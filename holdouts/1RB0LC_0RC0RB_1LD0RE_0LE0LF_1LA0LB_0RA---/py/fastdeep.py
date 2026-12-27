"""fast.py with the SWEEP folded in bulk over safe stretches: O(k) list work per left-end event instead of O(k^2).

A SWEEP visit to [m] ++ T (fast.py) handles the blocks of T from the last to the first.  At level s (block t = T[s],
S the processed suffix, |S| = n) it makes a visit to [t-1] ++ S and three CARRYs.  When all four nested visits are
clean (cf.py, `go_closed` in lean/Family.lean) the level is an exact affine map:

    new block  t - 18,      S[i] - 72*5^i  for i < n-1,      S[n-1] + 48*5^(n-1).

(first visit: -5 on t-1 and -18*5^i on S[i], +12*5^(n-1) on the last; each CARRY bumps the first block by 1 and
makes a clean visit: -4 on it, again -18*5^i and +12*5^(n-1).)  A stretch of consecutive levels a..b that are all
clean therefore adds, to the entry at absolute position j of T,
    -18 (its own level, if j is in a..b)  -  sum over levels s in a..b with s < j of 72*5^(j-s-1),
except that the last entry gets  + sum_s 48*5^(n_s - 1)  instead.  Summed over every level this is the known
left-end round t_j -> t_j - 18*5^j.

`Deep.sweep` decides cleanliness up front with a sufficient condition and folds every maximal stretch of such
levels at once (O(k)); every other level is done exactly as fast.py does it (nested visits, fallbacks, F-events).
Then it re-checks, on the result, the cleanliness conditions every folded visit needed; if any fails the whole
sweep is redone by fast.py's code.  Clean visits have no F-events and cannot halt, so halts and F-events are
seen exactly as before.  Only the step count is not kept inside folded stretches: `steps` is a lower bound
(`run_events` reports an estimate instead).

usage: python3 fastdeep.py check EVENTS [nosteps] [MACHINE]    # compare the left-end lists with fast.py
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import operator

import cf  # noqa: E402
import fast  # noqa: E402
import frames  # noqa: E402
import hybrid  # noqa: E402
import hybrid2  # noqa: E402
import rle  # noqa: E402

P5 = [1]


def p5(i):
    while len(P5) <= i:
        P5.append(P5[-1] * 5)
    return P5[i]


MIN_FOLD = 4      # fold only stretches at least this long
TAIL = 3          # the last TAIL levels are always done exactly (births)


class Deep(fast.Fast):
    def __init__(self, fa, **kw):
        super().__init__(fa, **kw)
        self.stats.update({"folded_levels": 0, "exact_levels": 0, "fold_undone": 0})

    def safe(self, T):
        """safe[s]: level s's own block allows the clean path (even, >= 20) and s is not one of the last TAIL
        levels.  What the level's visits need of the blocks after it is checked in `lowest`."""
        k = len(T)
        return [(T[s] % 2 == 0 and T[s] >= 20 and s < k - TAIL) for s in range(k)]

    def sweep(self, l, t0, depth):
        m, Tl = l[0], l[1:]
        k = len(Tl)
        if k < 3 * MIN_FOLD:
            return super().sweep(l, t0, depth)
        safe = self.safe(Tl)
        # stretches: from the last level down; a stretch of safe levels a..b (b deepest)
        nf = len(self.fev)
        try:
            r = self._sweep(m, Tl, safe, t0, depth)
        except fast.Fallback:
            del self.fev[nf:]
            raise
        except RecursionError:              # a folded stretch fed a level garbage: redo exactly
            r = None
        if r is None:                       # a folded visit was not clean after all: redo exactly
            del self.fev[nf:]
            self.stats["fold_undone"] += 1
            return super().sweep(l, t0, depth)
        return r

    def _sweep(self, m, Tl, safe, t0, depth):
        B, A = fast.B, fast.A
        k = len(Tl)
        t = t0 + 3 * m + 3 * sum(Tl) + k + 6
        tot = 5 * m + 5 * sum(Tl) + 2 * k + 7
        X, T = self.sub((1,), t, depth, B)
        tot += T
        t += T + 5
        cur = (1,) + X
        for _ in range(3):
            Y, T = self.sub(cur, t, depth, A)
            tot += T
            t += T
            cur = Y
        S = list(cur[1:])                   # processed suffix (deepest first built)
        checks = []                         # (stretch a, b, S length after) for re-checking
        s = k - 1
        while s >= 0:
            if safe[s]:
                b = s
                while s - 1 >= 0 and safe[s - 1]:
                    s -= 1
                a = s
                a = self.lowest(Tl, a, b, S)
                if a is not None and b - a + 1 >= MIN_FOLD:
                    S = self.fold(Tl, a, b, S)
                    checks.append((a, b))
                    self.stats["folded_levels"] += b - a + 1
                    s = a - 1
                    continue
                s = b                       # too short: do these levels exactly
            blk = Tl[s]
            self.stats["exact_levels"] += 1
            if blk < 8:
                raise fast.Fallback
            t += 2 * blk - 4
            X, T = self.sub((blk - 1,) + tuple(S), t, depth, B)
            if X[0] < 2:
                raise fast.Fallback
            tot += T
            t += T + 5
            cur = (1,) + X
            for _ in range(3):
                Y, T = self.sub(cur, t, depth, A)
                tot += T
                t += T
                cur = Y
            S = list(cur[1:])
            s -= 1
        if not self.recheck(S, checks):
            return None
        return 1, (0, 0), (m - 2,) + tuple(S), tot

    def fold(self, Tl, a, b, S):
        """levels b, b-1, ..., a in bulk: returns [T[a]-18, ...] ++ S', all as exact integers"""
        n0 = len(S)
        L = b - a + 1
        new = list(Tl[a:b + 1]) + S         # absolute positions a .. a+L+n0-1
        # middle contributions: entry at absolute j gets -72 * sum_{s=a}^{min(b, j-1)} 5^(j-s-1)
        #   = -72 * (5^(j-a) - 5^(j-min(b,j-1)-1)) / 4  = -18 * (5^(j-a) - 5^(j-1-min(b, j-1)))
        last = len(new) - 1
        for i in range(len(new)):
            j = a + i
            v = new[i]
            if j <= b:
                v -= 18                     # its own level
            top = min(b, j - 1)
            if i != last and top >= a:
                v -= 18 * (p5(j - a) - p5(j - 1 - top))
            new[i] = v
        # the last entry: + sum over levels s=a..b of 48*5^(n_s - 1), n_s = |S| at level s = (b - s) + n0
        if n0 >= 1:
            # n_s - 1 ranges over n0-1 .. n0-1+L-1
            new[last] = S[-1] + 48 * (p5(n0 - 1 + L) - p5(n0 - 1)) // 4
        return new

    @staticmethod
    def smin(j, W, b):
        """the lowest level s (<= b) whose visits still see entry j (> s, value W before level b) at >= 2
        after each of them: W - 18*(5^(j-s) - 5^(j-b-1)) >= 2.  Returns a level index (may exceed b: none)."""
        if W % 2:
            return j                        # an odd middle entry: no level above it is clean
        q = (W - 2) // 18 + p5(j - b - 1)   # need 5^(j-s) <= q
        if q < 1:
            return j
        e = max(0, (q.bit_length() - 1) * 43 // 100)
        while p5(e + 1) <= q:
            e += 1
        while e > 0 and p5(e) > q:
            e -= 1
        return j - e

    def lowest(self, Tl, a, b, S):
        """the lowest a' >= a such that the levels a'..b are all clean, given S (the suffix after b)"""
        need = a
        last = len(S) - 1
        if last < 0 or S[-1] % 2 or S[-1] < 2:
            return None
        for i in range(last):               # entries of S (not the last), absolute j = b + 1 + i
            j = b + 1 + i
            sm = self.smin(j, S[i], b)
            if sm > need:
                need = sm
        for j in range(a + 1, b + 1):       # the stretch's own blocks, seen by the levels above them
            sm = self.smin(j, Tl[j] - 18, j - 1) if Tl[j] >= 20 else j
            if sm > need:
                need = sm
        if need > b:
            return None
        return need

    def recheck(self, S, checks):
        """independent check of the result: S is the final T.  After the whole sweep every middle entry is >= 2
        and even, and so it was after each folded level (values only decrease through the sweep)."""
        last = len(S) - 1
        for j in range(len(S)):
            v = S[j]
            if v % 2 or v < 2:
                return False
        return True


class Deep2(Deep, hybrid2.Hybrid2):
    """Deep for the table whose F-event leaves the block-list shape (D1 = 1LF, F0 = 0LD): what the rules do not
    cover falls back to hybrid2.py instead of hybrid.py."""


def pick(fa):
    """(the class, the top-level simulator) for the frame-A table fa"""
    raw = fast.f05_run.needs_raw(fa)
    return (Deep2, hybrid2.PeelRLE) if raw else (Deep, hybrid.FastRLE)


class NoStepTables(fast.Tables):
    """fast.Tables without the step count of a clean visit (an O(k) big-integer sum per visit), and with the
    cleanliness test and the closed form done by map() over the list (the same functions, checked by `check`)"""

    def steps(self, l):
        return 0

    def clean(self, l):
        k = len(l)
        if k == 0 or l[0] % 2 != 1:
            return False
        if k == 1:
            return True
        if l[0] < 7 or l[-1] < 2 or l[-1] % 2:
            return False
        self.grow(k)
        if any(map(_ODD, l[1:k - 1])):
            return False
        return all(map(operator.ge, l[1:k - 1], self.th[1:k - 1]))

    def go(self, l):
        k = len(l)
        if k == 1:
            return (l[0] + 1,)
        e = self.eff.get(k)
        if e is None:
            e = self.eff[k] = tuple(cf.eff(k))
        return tuple(map(operator.add, l, e))


_ODD = (1).__and__


def drop_steps():
    """make every clean visit count 0 steps: lists, exits and F-events are unchanged, step counts are not kept"""
    fast.TAB.__class__ = NoStepTables


class Stop(Exception):
    pass


def run_events(machine, events, cls=None, on_event=None, h=None):
    fr, fa, st = frames.info(machine)
    deep, top = pick(fa)
    h = (cls or deep)(fa)
    sim = top(fa)
    sim.q = ord(st) - 65
    h.sim = sim
    h.top = []
    cnt = [0]

    def ev(s, l):
        if all(all(c == 0 for c in w) for w, n in s.left):
            cnt[0] += 1
            if on_event:
                on_event(cnt[0], s, l)
            else:
                h.top.append(list(l))
            if cnt[0] >= events:
                raise Stop
    try:
        h._run(sim, 0, stop_left=False, N=None, on_event=ev)
        return h, "end"
    except Stop:
        return h, "events"
    except rle.Halt:
        return h, "halt"


if __name__ == "__main__":
    import time
    if sys.argv[1] == "check":
        n = int(sys.argv[2])
        rest = [a for a in sys.argv[3:] if a != "nosteps"]
        M = rest[0] if rest else "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"
        t0 = time.time()
        if "nosteps" in sys.argv[3:]:
            drop_steps()
        h1, r1 = run_events(M, n, cls=fast.Fast2 if fast.f05_run.needs_raw(frames.info(M)[1]) else fast.Fast)
        t1 = time.time()
        h2, r2 = run_events(M, n)
        t2 = time.time()
        same = h1.top == h2.top
        f1 = [(y, c) for (_, y, c) in h1.fev]
        f2 = [(y, c) for (_, y, c) in h2.fev]
        print("events", len(h1.top), len(h2.top), "lists equal:", same, "F-events", len(f1), len(f2), f1 == f2,
              "fast %.1fs deep %.1fs" % (t1 - t0, t2 - t1), h2.stats)
        if not same:
            for i, (x, y) in enumerate(zip(h1.top, h2.top)):
                if x != y:
                    print("first difference at event", i + 1)
                    break

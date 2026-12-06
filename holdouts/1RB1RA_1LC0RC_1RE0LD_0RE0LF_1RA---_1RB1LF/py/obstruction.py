"""Is there a mod-2^t obstruction?  Tests whether the values carried onto the leftmost digit avoid 2^t - 1 for a
structural reason (lead 13 of leads-50-20261206).  The digit map is the one of lean/Wave.lean (see model.py, fast.py);
step counts are left out, so this runs much faster than fast.py.

  python3 obstruction.py orbit [VISITS]       the real orbit: trailing 1s of the value at each visit of the left end,
                                              against a fair-coin model (default 29 visits, about 10 s)
  python3 obstruction.py random [SECONDS]     random digit lists (1 to 5 digits, each 1..200), up to 6 visits each:
                                              halts found against the halts the coin model predicts (default 60 s)
  python3 obstruction.py periods [CYCLES]     per digit (level): eventual period of the wave values arriving there,
                                              and how many of them are odd (default 2*10^6 cycles)

A *stuck* level is one whose wave values have become periodic and all even: no wave passes it again, so the start
never halts.  random counts these separately (they are a second, provable way not to halt).
"""
import sys, random, time
from collections import Counter
from functools import lru_cache

FIRST = [26, 13, 9, 6]


class Stuck(Exception):
    pass


@lru_cache(maxsize=None)
def exit_(k, L):
    """Cycles until a wave passes digit k-1: (cycles, value reaching digit k (stops included), lowest k digits)."""
    if k == 0:
        return 1, 61, ()
    low, d = L[:k - 1], L[k - 1]
    n = add = 0
    seen = set()
    while True:
        n1, c1, low = exit_(k - 1, low)
        n += n1
        a = d + c1
        if a % 2:
            return n, add + a // 2, low + (a // 2 + 1,)
        if (low, a) in seen:
            raise Stuck(k)
        seen.add((low, a))
        d = a // 2 + 3
        add += a // 2


def left_chain(a, low):
    ps = list(low)
    while True:
        if a == 1:
            return None
        if a % 2:
            ps.append(a // 2 + 1)
            a //= 2
        else:
            return ps + [a // 2 + 3, a // 2]


def visits(ds, count):
    """(cycles, value carried onto the leftmost digit, digits afterwards or None for a halt) at each visit."""
    cyc = 0
    for _ in range(count):
        n, a, low = exit_(len(ds), tuple(ds))
        cyc += n
        new = left_chain(a, low)
        yield cyc, a, new
        if new is None:
            return
        ds = new


def ones(a):
    return (a ^ (a + 1)).bit_length() - 1


def orbit(n):
    tr = []
    for i, (cyc, a, new) in enumerate(visits(FIRST, n), 1):
        tr.append(ones(a))
        print(f"visit {i:3d}  cycle {cyc:.4e}  {a.bit_length():3d} bits  {tr[-1]} trailing 1s")
    print("\nat least t trailing 1s:   t  observed  fair coin (n/2^t)")
    for t in range(max(tr) + 2):
        print(f"                        {t:3d}  {sum(x >= t for x in tr):8d}  {len(tr) / 2 ** t:9.2f}")


def rand(seconds, seed=1):
    random.seed(seed)
    starts = halts = events = 0
    pred = 0.0
    stuck, tr = Counter(), Counter()
    t0 = time.time()
    while time.time() - t0 < seconds:
        ds = [random.randint(1, 200) for _ in range(random.randint(1, 5))]
        starts += 1
        try:
            for cyc, a, new in visits(ds, 6):
                events += 1
                tr[min(ones(a), 10)] += 1
                pred += 2.0 ** -(a.bit_length() - 1)   # chance that a b-bit value is all ones
                halts += new is None
        except Stuck as s:
            stuck[s.args[0]] += 1
        if exit_.cache_info().currsize > 10 ** 6:
            exit_.cache_clear()
    print(f"{starts} random starts, {events} visits of the left end: {halts} halts, the coin model predicts {pred:.1f}")
    print(f"stuck (a level never passes again): {sum(stuck.values())} starts; by level {sorted(stuck.items())}")
    print("trailing 1s of the values carried onto the leftmost digit (10 = 10 or more):", sorted(tr.items()))


def periods(cycles):
    ds, arr = list(FIRST), {}
    for _ in range(cycles):
        a, i = ds[0] + 61, 0
        while True:
            y = ds[i + 1] if i + 1 < len(ds) else 0
            arr.setdefault(i, []).append(a)
            if i + 1 >= len(ds):
                ds.append(0)
            if a % 2:
                ds[i], a, i = a // 2 + 1, y + a // 2, i + 1
            else:
                ds[i], ds[i + 1] = a // 2 + 3, y + a // 2
                break
    for k in sorted(arr):
        v = arr[k]
        n = len(v)
        for p in range(1, n // 3 + 1):
            if all(v[i] == v[i + p] for i in range(n - 2 * p - 1, n - p)):
                i = n - p - 1
                while i >= 0 and v[i] == v[i + p]:
                    i -= 1
                print(f"level {k:2d}: {n:8d} waves, periodic after {i + 1} with period {p}, "
                      f"{sum(x % 2 for x in v[-p:])} of them odd")
                break
        else:
            print(f"level {k:2d}: {n:8d} waves, no period yet")


if __name__ == "__main__":
    sys.setrecursionlimit(100000)
    what = sys.argv[1] if len(sys.argv) > 1 else "orbit"
    arg = float(sys.argv[2]) if len(sys.argv) > 2 else None
    if what == "orbit":
        orbit(int(arg or 29))
    elif what == "random":
        rand(arg or 60)
    else:
        periods(int(arg or 2e6))

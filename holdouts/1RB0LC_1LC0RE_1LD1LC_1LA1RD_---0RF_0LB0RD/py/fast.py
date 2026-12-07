"""The digit map of model.py, accelerated like the mirror's fast.py (1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF):
the effect of the lowest k digits until a wave leaves them is memoized (like Hashlife), so the run jumps from one
wave leaving the tape to the next.

Waves, not cycles, are the unit here: each cycle sends two waves right from the first digit, the first with carry 4
(value x + 4), the second with carry 0 (value = the new first digit).  A wave reaching a digit d with carry c has
value a = d + c; a even: the digit becomes a/2 + 1 and the wave passes on with carry a/2 - 1; a = 2j + 1 odd: the
digit becomes j + 4, the next digit gets j + 1, and the wave stops.

exit(k, L, ph): L the lowest k digits (nearest the head first), ph = which wave of a cycle comes next (0: carry 4,
1: carry 0).  Waves run until one passes digit k-1; meanwhile waves that stop on digit k-1 add to digit k.  Returns
(waves, add, L', ph'): `add` is everything digit k received (the stops and the passing wave's carry).

usage: python3 fast.py EVENTS          the first EVENTS waves leaving the tape (stops at a halt), then the odds
                                       (MEMO=n bounds the memo, default 3,000,000 entries, about 4 GB)
       python3 fast.py check CYCLES    compare with model.py cycle by cycle at every exit, up to CYCLES cycles
"""
import sys
from functools import lru_cache
import model


@lru_cache(maxsize=int(__import__("os").environ.get("MEMO", "3000000")))
def exit_(k, L, ph):
    if k == 0:
        return 1, (4 if ph == 0 else 0), (), 1 - ph
    low, d = L[:k - 1], L[k - 1]
    n = add = 0
    while True:
        n1, c1, low, ph = exit_(k - 1, low, ph)
        n += n1
        a = d + c1
        if a % 2 == 0:
            return n, add + a // 2 - 1, low + (a // 2 + 1,), ph
        j = (a - 1) // 2
        d = j + 4
        add += j + 1


def end_chain(a, low):
    """Wave with carry a arriving past the last digit.  New digit list, or None for a halt."""
    ps = list(low)
    while True:
        if a % 2 == 0:
            if a <= 2:
                return None
            ps.append(a // 2 + 1)
            a = a // 2 - 1
        else:
            j = (a - 1) // 2
            return ps + [j + 4, j + 1]


def events(ds, count, ph=0):
    """Yield (waves, a, digits) at each wave that leaves the tape: a is its value past the last digit."""
    waves = 0
    for _ in range(count):
        n, add, low, ph = exit_(len(ds), tuple(ds), ph)
        waves += n
        new = end_chain(add, low)
        yield waves, ph, add, new
        if new is None:
            return
        ds = new


def main():
    if sys.argv[1] == "check":
        # wave by wave with model.wave (the first wave of a cycle on D[0] + 4, the second on the new first digit)
        N = int(float(sys.argv[2]))
        ev = events(model.FIRST, 10 ** 9)
        nxt = next(ev)
        ds, w, nchk = list(model.FIRST), 0, 0
        while w < 2 * N:
            ds = model.wave(ds[1:], ds[0] + 4) if w % 2 == 0 else model.wave(ds[1:], ds[0])
            w += 1
            if w == nxt[0]:
                assert ds == nxt[3], (w, ds, nxt)
                nchk += 1
                nxt = next(ev)
        print(f"{N} cycles ({2 * N} waves): all {nchk} exits agree with model.py wave by wave")
        return
    import time
    t0 = time.time()
    bits = []
    for waves, ph, a, new in events(model.FIRST, int(sys.argv[1])):
        bits.append(a.bit_length())
        t = ((a + 2) & -(a + 2)).bit_length() - 1
        print(f"waves {waves:.4e} (cycles {waves / 2:.4e})  value {a.bit_length()} bits, a + 2 has {t} trailing 0s, "
              f"{'HALT' if new is None else str(len(new)) + ' digits'}  [{time.time() - t0:.0f}s, "
              f"memo {exit_.cache_info().currsize}]", flush=True)
    odds(bits)


def odds(bits):
    """Heuristic: a wave leaving the tape with a b-bit value is 2^t - 2 with chance 2^-(b-1); later exits gain bits
    at the mean rate seen so far."""
    past = sum(2.0 ** -(b - 1) for b in bits)
    g = (bits[-1] - bits[0]) / (len(bits) - 1)
    fut = sum(2.0 ** -(bits[-1] + g * i - 1) for i in range(1, 1000))
    print(f"{len(bits)} exits; expected halts so far {past:.3f} (seen 0); about {g:.1f} bits per exit; "
          f"from here on about {fut:.1e}")


if __name__ == "__main__":
    main()

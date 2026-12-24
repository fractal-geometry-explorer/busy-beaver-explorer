"""DeepMind's map (lean/DMMap.lean, `DM.next`) in Python, with its two loops jumped in one step.

  F_even d k b c, k >= 2   ->  F_even (d + j) (k - 2j) (b + 3j) c,  j = k div 2    (the last case of `next`, j times)
  E true a b c, a odd >= 5 ->  E true 3 (b + 3(a - 3)) c                            (`enterF_d1`, (a - 3)/2 times)

usage: python3 py/dmorbit.py check [N]    the jumped map against plain `next` on the first N plain steps (default 10^5)
       python3 py/dmorbit.py run [N]      N jumped steps from `start` (default 3,000,000, about 4 minutes): halt or
                                          not, size of the counters, and how far below that size the sweep end falls
       python3 py/dmorbit.py family       E false (3*4^j - 2) b c halts for j = 1..13 (random b, c)
       python3 py/dmorbit.py odds [FILE]  from the output of `run` (default py/results/dmorbit_run_3e6.txt): a
                                          geometric fit of the gaps' tail, and what it gives for a halt after the run

The machine halts iff the orbit reaches E true 1 b c (`halts_iff_E1`, lean/OneCase.lean). That state follows
F_even 2 1 b c or F_even 0 0 0 0, so a halt needs a sweep to end (k <= 1) with d = 2 or 0, while d there is
otherwise about as large as the counters. `run` records the gap in bits between the two.  (Sharper, in
lean/Ten.lean: the machine halts iff the orbit reaches E false 10 b c, `halts_iff_Ef10`.)
"""
import random
import sys


def mkE(m, b, c):
    return ("E", m % 2 == 1, m, b, c)


def c0(d, a, b):
    if a % 2 == 0:
        return ("F", d, a // 2, b, 0)
    if a == 1:
        return None
    if a == 3:
        return mkE(d + b + 2, 3, 0)
    return mkE(d + 1, a - 4, b + 3)


def nxt(s):
    """`DM.next`, case by case."""
    if s[0] == "E":
        _, q, a, b, c = s
        if not q:
            if a % 2 == 0:
                return ("F", 0, a // 2, b, c)
            if a == 3:
                return mkE(b + 2, c + 3, 0)
            return None
        if a == 0:
            if b == 0:
                return None if c == 0 else mkE(c + 1, 3, 0)
            return c0(2, b, c)
        if a % 2 == 0:
            return ("F", 1, a // 2, b, c)
        if a == 1:
            return None
        if a == 3:
            return mkE(b + 3, c + 3, 0)
        return ("E", True, a - 2, b + 6, c)
    _, d, k, b, c = s
    if k == 0:
        if b == 0:
            return mkE(d + 1, 3, 0) if c == 0 else ("F", d + 1, 0, c, 0)
        return c0(d + 1, b, c)
    if k == 1:
        if d == 0:
            return mkE(b + 2, c + 3, 0)
        if d == 1:
            return ("E", True, b + 4, c, 0)
        return mkE(d - 1, b + 4, c)
    return ("F", d + 1, k - 2, b + 3, c)


def jump(s):
    """One step of `next`, or a whole loop of it; also returns how many plain steps that was."""
    if s[0] == "F" and s[2] >= 2:
        j = s[2] // 2
        return ("F", s[1] + j, s[2] - 2 * j, s[3] + 3 * j, s[4]), j
    if s[0] == "E" and s[1] and s[2] % 2 == 1 and s[2] >= 5:
        j = (s[2] - 3) // 2
        return ("E", True, 3, s[3] + 6 * j, s[4]), j
    return nxt(s), 1


START = ("E", True, 3, 0, 0)


def bits(s):
    return max(x.bit_length() for x in s[1:] if not isinstance(x, bool))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "run"
    if mode == "check":
        N = int(sys.argv[2]) if len(sys.argv) > 2 else 10 ** 5
        s, t, done = START, START, 0
        while done < N:
            t, j = jump(t)
            for _ in range(j):
                s = nxt(s)
            done += j
            assert s == t, (done, s, t)
        print("jumped map = plain map on the first %d plain steps" % done)
    elif mode == "family":
        rnd = random.Random(1)
        for j in range(1, 14):
            for _ in range(5):
                s, n = ("E", False, 3 * 4 ** j - 2, rnd.randrange(10 ** 6), rnd.randrange(10 ** 6)), 0
                while s is not None:
                    last, (s, _) = s, jump(s)
                    n += 1
                    assert n < 10 ** 4
                assert last[:3] == ("E", True, 1), (j, last)
        print("E false (3*4^j - 2) b c reaches E true 1 . . and halts: j = 1..13, 5 random (b, c) each")
    elif mode == "odds":
        import math
        import os
        import re
        f = sys.argv[2] if len(sys.argv) > 2 else os.path.join(os.path.dirname(__file__), "results", "dmorbit_run_3e6.txt")
        t = open(f).read()
        nbits = int(re.search(r"largest counter (\d+) bits", t).group(1))
        h = {int(a): int(b) for a, b in re.findall(r"(\d+): (\d+)", t.split("gap: count")[1])}
        tot = sum(h.values())
        xs = list(range(4, 23))
        ys = [math.log2(sum(v for k, v in h.items() if k >= g) / tot) for g in xs]
        mx_, my_ = sum(xs) / len(xs), sum(ys) / len(ys)
        sl = sum((x - mx_) * (y - my_) for x, y in zip(xs, ys)) / sum((x - mx_) ** 2 for x in xs)
        ic = my_ - sl * mx_
        # a halt at a sweep end with n-bit counters needs a gap of about n - 2 bits; sum over n > nbits
        l2 = math.log2(tot / nbits) + ic + sl * (nbits - 2) - math.log2(1 - 2 ** sl)
        print("share of sweep ends with a gap of at least g bits: about 2^(%.2f - %.3f g) (fit on g = 4..22)" % (ic, -sl))
        print("sweep ends per bit of the counters: %.2f" % (tot / nbits))
        print("if that tail went on to gaps of %d bits: expected halts after the run about 10^%d" % (
            nbits, round(l2 * math.log10(2))))
    else:
        N = int(sys.argv[2]) if len(sys.argv) > 2 else 3000000
        s, mx, hist, worst, plain = START, 0, {}, (0, 0, 0), 0
        for i in range(N):
            if i % 4096 == 0 or s[0] == "F":
                mx = max(mx, bits(s))
            if s[0] == "F" and s[2] <= 1 and i > 100:
                gap = mx - s[1].bit_length()
                hist[gap] = hist.get(gap, 0) + 1
                if gap > worst[0]:
                    worst = (gap, i, mx)
            s, j = jump(s)
            plain += j
            if s is None:
                print("HALT after %d jumped steps" % (i + 1))
                break
        else:
            print("no halt in %d jumped steps (%d-bit count of plain steps); largest counter %d bits" % (
                N, plain.bit_length(), bits(s)))
        print("sweep ends after step 100: %d. Gap in bits between the counters' size and d at the sweep end:" % sum(hist.values()))
        print("  largest gap %d bits (jumped step %d, counters then %d bits)" % worst)
        print("  gap: count   " + "  ".join("%d: %d" % kv for kv in sorted(hist.items())))

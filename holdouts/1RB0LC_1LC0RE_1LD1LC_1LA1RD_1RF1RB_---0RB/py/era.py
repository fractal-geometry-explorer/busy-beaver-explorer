"""Era map of 1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB (DeepMind's nextStack516, extended with the halt case).

A mode-0 configuration is  0^inf A>0 1^(d1+1) 0 1^(d2+1) 0 ... 1^(dn+1) 0^inf, written R = [d1, ..., dn].
next(R) is the next mode-0 configuration, or HALT. DeepMind proves next = nextStack516 when weight(R) is even
(weight = sum(d+1)); for odd weight the same scan either reaches the right end with an odd remainder (halt,
scan_odd_tail_halts) or turns back as in scanOut. This file transcribes scanOut/turnBOut/drainScanOut literally.

  python3 era.py validate N     compare with the raw machine for the first N steps
  python3 era.py run K          iterate K eras from [3], print stats
"""
import sys

HALT = None
W10, W010 = 0, 1


def bumpR(R):
    return [0] if not R else [R[0] + 1] + R[1:]


def drain(ws, c, R):
    # drainScanOut: ws consumed head first
    R = list(R)
    for w in ws:
        if w == W10:
            c += 1
            R = bumpR(R)
        else:
            R = [c] + R
            c = 1
    return [c + 1] + bumpR(R)


def turnBOut(ws, R):
    c0 = 1 if not R else R[0] + 2
    R0 = R[1:]
    if not ws:
        return [c0 + 2] + R0
    if ws[0] == W10:
        return drain(ws[1:], c0 + 2, R0)
    return drain([W10] + ws[1:], c0 + 1, R0)


def eat(k, ws):
    # eatPairsWs: prepend k//2 copies of w10
    return [W10] * (k // 2) + ws


def scanOut(R, k, ws):
    i = 0
    while True:
        if i == len(R):
            if k % 2 == 1:
                return HALT
            return turnBOut(eat(k, ws), [])
        if k % 2 == 0:
            return turnBOut(eat(k, ws), R[i:])
        ws = [W010] + eat(k, ws)
        k = R[i]
        i += 1


def nxt(R):
    if not R:
        return turnBOut([], [])
    return scanOut(R[1:], R[0] + 1, [])


def weight(R):
    return sum(d + 1 for d in R)


# ---------------- raw machine
TM = "1RB0LC_1LC0RE_1LD1LC_1LA1RD_1RF1RB_---0RB"


def table():
    t = {}
    for s, grp in enumerate(TM.split("_")):
        for r in range(2):
            x = grp[3 * r:3 * r + 3]
            t[(s, r)] = None if x[2] == "-" else (int(x[0]), 1 if x[1] == "R" else -1, ord(x[2]) - 65)
    return t


def raw_mode0(nsteps):
    """yield (step, R) at every raw configuration 0^inf A>0 <encUnary R> with blank left."""
    t = table()
    tape = {}
    pos, st = 0, 0
    lo = 0
    for step in range(nsteps):
        if st == 0 and tape.get(pos, 0) == 0 and all(tape.get(p, 0) == 0 for p in range(lo, pos)):
            # decode right
            cells = []
            p = pos + 1
            hi = max(tape) if tape else pos
            while p <= hi:
                cells.append(tape.get(p, 0)); p += 1
            s = "".join(map(str, cells)).rstrip("0")
            ok = s == "" or (s[0] == "1")
            if ok:
                blocks = s.split("0")
                if all(blocks):
                    yield step, [len(b) - 1 for b in blocks] if s else []
        tr = t[(st, tape.get(pos, 0))]
        if tr is None:
            yield step, "HALT"
            return
        w, d, ns = tr
        tape[pos] = w
        pos += d
        lo = min(lo, pos)
        st = ns


def validate(n):
    gen = raw_mode0(n)
    seen = [R for _, R in gen]
    # first era state reached is [3]; check consecutive pairs
    i0 = seen.index([3])
    R = [3]
    cnt = 0
    for R2 in seen[i0 + 1:]:
        R = nxt(R)
        assert R == R2, (cnt, R, R2)
        cnt += 1
    print("validated", cnt, "eras within", n, "raw steps; last", R, "raw mode0 hits", len(seen))


if __name__ == "__main__":
    if sys.argv[1] == "validate":
        validate(int(float(sys.argv[2])))
    elif sys.argv[1] == "run":
        R = [3]
        for i in range(int(float(sys.argv[2]))):
            R = nxt(R)
            if R is HALT:
                print("HALT at era", i + 1); break
            if i < 60 or i % 100000 == 0:
                print(i + 1, weight(R) % 2, R if len(R) < 12 else (len(R), R[:6]))


# ---------------- run-length version (ws as segment counts), same results, O(len R) per era
def _bumpn(R, a):
    if a == 0:
        return R
    if not R:
        return [a - 1]
    return [R[0] + a] + R[1:]


def drain_rl(seg, c, R):
    """seg = [a0, ..., am]: w10^a0 w010 w10^a1 ... w010 w10^am."""
    for i, a in enumerate(seg):
        c += a
        R = _bumpn(R, a)
        if i + 1 < len(seg):
            R = [c] + R
            c = 1
    return [c + 1] + _bumpn(R, 1)


def turn_rl(seg, R):
    c0 = 1 if not R else R[0] + 2
    R0 = R[1:]
    if seg[0] > 0:
        return drain_rl([seg[0] - 1] + seg[1:], c0 + 2, R0), 0
    if len(seg) == 1:
        return [c0 + 2] + R0, 0
    return drain_rl([1 + seg[1]] + seg[2:], c0 + 1, R0), 1   # turnHeadBonus = 1


def nxt_rl(R, info=None):
    """returns next R, or HALT; info (dict) gets 'bonus' and 'crossed' (blocks crossed by the scan)."""
    if not R:
        out, b = turn_rl([0], [])
        return out
    k = R[0] + 1
    seg = [0]
    i = 1
    while True:
        if i == len(R):
            if k % 2 == 1:
                return HALT
            seg[0] += k // 2
            out, b = turn_rl(seg, [])
            break
        if k % 2 == 0:
            seg[0] += k // 2
            out, b = turn_rl(seg, R[i:])
            break
        seg[0] += k // 2
        seg = [0] + seg
        k = R[i]
        i += 1
    if info is not None:
        info['bonus'] = b
        info['crossed'] = i - 1
    return out


def era_steps(R):
    """machine steps of the era from mode-0 configuration R (formula; checked against the raw machine on
    every era in the first 10^7 steps by `era.py validate_steps`; only for eras that turn on a w10, the
    only kind that occurs on the orbit; returns None otherwise)."""
    if not R:
        return None
    k = R[0] + 1
    seg = [0]
    i = 1
    eat = cross = 0
    while True:
        if i == len(R):
            if k % 2:
                return None
            break
        if k % 2 == 0:
            break
        seg[0] += k // 2; eat += k // 2
        seg = [0] + seg
        cross += 1
        k = R[i]; i += 1
    seg[0] += k // 2; eat += k // 2
    if seg[0] == 0:
        return None
    c = (1 if i == len(R) else R[i] + 2) + 2
    seg[0] -= 1
    s = 9 + 2 * eat + 3 * cross
    for j, a in enumerate(seg):
        s += 2 * a * c + a * (a - 1) + 4 * a
        c += a
        if j + 1 < len(seg):
            s += 3; c = 1
    return s + 2 * c


def validate_steps(n):
    ev = list(raw_mode0(n))
    i0 = [R for _, R in ev].index([3])
    m = 0
    for (s1, R1), (s2, R2) in zip(ev[i0:], ev[i0 + 1:]):
        assert era_steps(R1) == s2 - s1, (R1, s2 - s1, era_steps(R1))
        m += 1
    print("step formula exact on", m, "eras; blank tape reaches [3] at step", ev[i0][0])


if __name__ == "__main__" and sys.argv[1] == "validate_steps":
    validate_steps(int(float(sys.argv[2])))

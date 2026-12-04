"""Digit model of 1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD: a counter whose digits are blocks of 1s, with carry waves.

Visit: state A at the left end of the tape.  At every visit the tape is  A>0 1^b0 0 1^b1 0 ... 0 1^bk  (or the
same with the head on the first 1).  A *cycle start* is a visit with b0 = 2; write D = [b1, ..., bk] for the digits.

One cycle (found from the run by the carry screen of tools/py/bbtools/levgram.py and fitted exactly):
  * the low digit goes 2 -> 4 -> 5 while the first digit goes x -> x+1 -> x+3 (three visits);
  * a carry wave runs right starting on that digit with value a = x + 4;
  * a second wave runs right starting on the new first digit, with a = that digit;
  * a wave on value a whose next digit is z (z = 0 past the last digit):
        a even: leaves a/2 + 1 and goes on to the next digit with  a <- z + a/2 - 1;
        a odd, a = 2j+1: leaves j + 4, the next digit becomes z + j + 1, and the wave stops.
    Past the last digit an even a <= 2 halts the machine (checked directly by `halts`).
So the machine halts exactly when a wave leaves the tape with a = 2^t - 2 (then a -> a/2 - 1 stays even down to 2).
This is the mirror image of the carry wave of 1RB1RA_1LC0RC_1RE0LD_0RE0LF_1RA---_1RB1LF (odd and even exchanged,
2^t - 1 there), whose reduction is proved in Lean there.

usage: python3 model.py check [STEPS]   direct simulation (default 3*10^7 steps), every cycle start compared
       python3 model.py halts [YMAX]     from A>0 1^3 0 1^y (a single wave of value y reaching the end): halts
                                         exactly for y = 2^t - 2, y <= YMAX (default 200), direct simulation
       python3 model.py run CYCLES       iterate the map; print every wave that leaves the tape
"""
import sys

M = "1RB0LC_1LC0RE_1LD1LC_1LA1RD_---0RF_0LB0RD"
FIRST = [4, 6, 8, 5]         # the digits at the cycle start of step 544


def table():
    T = {}
    for i, p in enumerate(M.split("_")):
        for r in (0, 1):
            t = p[3 * r:3 * r + 3]
            T[(i, r)] = None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return T


def visits(tape, steps, limit=None):
    """Direct run from `tape` (dict pos -> symbol, head at 0, state A); yields (step, form, blocks) at visits."""
    T = table(); pos = st = n = 0; lo = min(tape) if tape else 0; hi = max(tape) if tape else 0
    while n < steps:
        r = tape.get(pos, 0); t = T[(st, r)]
        if t is None:
            yield (n, "HALT", None); return
        w, d, st = t; tape[pos] = w; pos += d; n += 1
        if pos < lo: lo = pos
        if pos > hi: hi = pos
        if st == 0 and pos == lo:
            while hi > lo and not tape.get(hi, 0): hi -= 1
            s = "".join(str(tape.get(k, 0)) for k in range(pos, hi + 1))
            yield (n, s[0], [len(x) for x in s[1:].split("0")] if len(s) > 1 else [])


def wave(ds, a, log=None):
    """New digits from the wave's digit on (ds = the digits right of it), or None for a halt."""
    out, i = [], 0
    while True:
        past = i >= len(ds)
        z = 0 if past else ds[i]
        if past and log is not None and i == len(ds):
            log.append(a)
        if a % 2 == 0:
            if past and a <= 2:
                return None
            out.append(a // 2 + 1); a = z + a // 2 - 1; i += 1
        else:
            j = (a - 1) // 2
            out.append(j + 4); out.append(z + j + 1)
            return out + ds[i + 1:]


def cycle(D, log=None):
    w = wave(D[1:], D[0] + 4, log)
    return None if w is None else wave(w[1:], w[0], log)


def check(steps):
    starts = [b[1:] for n, f, b in visits({}, steps) if f == "0" and b and b[0] == 2 and n > 541]
    assert starts[0] == FIRST, starts[0]
    bad = sum(1 for a, b in zip(starts, starts[1:]) if cycle(a) != b)
    print("%d cycles compared up to %d steps, %d mismatches" % (len(starts) - 1, steps, bad))
    return bad == 0


def halts(ymax):
    ok = True
    for y in range(2, ymax + 1):
        s = "0" + "1" * 3 + "0" + "1" * y
        tape = {i: int(c) for i, c in enumerate(s)}
        # the wave alone: stop at the first return to the left end
        h = next(visits(tape, 50 * y * y + 1000), (0, "none", None))[1] == "HALT"
        # a single wave of value y with nothing to its right: model says halt iff y + 2 is a power of two
        pred = (y + 2) & (y + 1) == 0
        if h != pred:
            ok = False; print("mismatch at y =", y, h, pred)
    print("halting tapes A>0 1^3 0 1^y, y <= %d: %s" % (ymax, "as predicted (y = 2^t - 2)" if ok else "MISMATCH"))
    return ok


def run(n):
    D, log = list(FIRST), []
    for k in range(n):
        m = len(log)
        D = cycle(D, log)
        if D is None:
            print("HALT at cycle", k); return
        for a in log[m:]:
            t = ((a + 2) & -(a + 2)).bit_length() - 1
            print("cycle %d: a wave leaves the tape with a %d-bit value (a + 2 has %d trailing zero bits)"
                  % (k, a.bit_length(), t))
    print("no halt in %d cycles; %d digits, the largest has %d bits" % (n, len(D), max(D).bit_length()))


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    if cmd == "check":
        check(int(float(sys.argv[2])) if len(sys.argv) > 2 else 30_000_000)
    elif cmd == "halts":
        halts(int(sys.argv[2]) if len(sys.argv) > 2 else 200)
    else:
        run(int(float(sys.argv[2])))

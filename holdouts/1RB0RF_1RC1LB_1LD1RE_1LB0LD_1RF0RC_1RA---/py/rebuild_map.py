"""The rebuild map of 1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA--- on whole numbers.

`conf (L, Z)` is the tape  ... 1 1 (0 1)^L 0 C> 1 b0 0000 b1 0000 ...  (b0 b1 ... the bits of Z, lowest first): the left
counter has just started again from 0.  `rebuild` is `next` of lean/Rebuild.lean, proved there for all sizes: it reads
the base-4 digits of Z up to the first 2 or 3.  If Z has only the digits 0 and 1 it returns None; `after_low` then
follows the machine on with the rules quoted in OUTSIDE.md (not proved here) until it halts, loops, or the counters are
in step again.

Away from the top of Z the map does not know L: it is `F` on whole numbers, and a negative number stands for 1s without end.

usage: python3 rebuild_map.py check STEPS    every number of the map against the machine, cell by cell, for STEPS steps
       python3 rebuild_map.py run N          N rebuilds from blank tape
       python3 rebuild_map.py queue BIN N    the same L as c/rebuild_queue.cpp (BIN) after each of N rebuilds
       python3 rebuild_map.py cycles B       the cycles of F from every odd negative number down to -B
       python3 rebuild_map.py low L          what happens to every number with digits 0 and 1 and top bit L, L = 2, 4, ...
"""
import itertools, subprocess, sys, time
from collections import Counter
M = "1RB0RF_1RC1LB_1LD1RE_1LB0LD_1RF0RC_1RA---"
START = (6, 61)                 # reached from blank tape after 165 steps and one full count of the left counter


def tz(x): return (x & -x).bit_length() - 1


def eat(L, v, s):
    """the left counter (L, v), the right number s > 0 behind four 0s: ((L', v', z'), True) when the counters are in
    step again, ((L', v', 0), False) if the number runs out"""
    while True:
        k = tz(s); m = k // 2; s >>= k + 1; v = 2 * (v + (1 << (k + 1)) - 1) + 1
        a = 5 * m + (4 if k & 1 else 1); L += 1 + a; v <<= a
        if not k & 1: return (L, v, 2 * s + 1), True
        if not s: return (L, v, 0), False


def rebuild(L, Z):
    (L, v, z), ok = eat(L + 1, 0, Z >> 1)
    return (L, z + (1 << L) - v) if ok else None


def F(Z):
    """the map without the top of Z: (F(Z), j) for an odd Z that is not low"""
    (L, v, z), ok = eat(0, 0, Z >> 1); assert ok
    return z - v, (L - 2) // 5


def digits_low(Z): return not any(Z >> i & 1 for i in range(1, Z.bit_length(), 2))


def after_low(L, Z):
    """the end of a low number: "halts", "loops" or "goes on" """
    (L, v, _), ok = eat(L + 1, 0, Z >> 1); assert not ok
    Z = (1 << L) - v; v = 0

    def put(word, L, v):        # word nearest the head first
        return L + len(word), (v << len(word)) | int(word[::-1], 2)
    while True:                 # one 1 before the right number
        if Z & 1: return "goes on"
        d = tz(Z); Z >>= d + 1; v += (1 << (d + 1)) - 2; assert v < 1 << L
        if not d & 1: return "goes on"
        L, v = put("0" * (5 * (d // 2) + 3) + "1", L, v)
        if not Z: return "goes on"
        r = tz(Z) ; Z >>= r + 1; v += (1 << (r + 1)) - 1
        while True:
            assert v < 1 << L
            if r & 1: L, v = put("01" + "0" * (5 * (r // 2) + 3) + "1", L, v); break
            L, v = put("1" + "0" * (5 * (r // 2)) + "1", L, v)
            while True:
                if not Z: return "loops"
                if Z & 1: return "halts"
                if Z & 3 == 2: L, v = put("00111", L, v); Z >>= 2
                elif Z & 7 == 4: return "goes on"
                elif Z & 15: break
                else: L, v = put("1" * 10, L, v); Z >>= 4
            Z >>= 4; r = tz(~Z) + 1; Z >>= r; L, v = put("01111111", L, v); v += (1 << (r + 1)) - 1


def main():
    cmd, n = sys.argv[1], int(sys.argv[-1])
    if cmd == "check":
        T = [[None if r[i] == "-" else (int(r[i]), 1 if r[i + 1] == "R" else -1, ord(r[i + 2]) - 65) for i in (0, 3)] for r in M.split("_")]
        tape = {}; h = q = 0; want = START; found = 0
        for k in range(n):
            if q == 2 and tape.get(h) and not tape.get(h - 1, 0):
                L, Z = want; lo, hi = min(tape), max(tape)
                if (all(tape.get(h - 1 - i, 0) == (i % 2 if i <= 2 * L else 1 if i < 2 * L + 3 else 0) for i in range(max(h - lo + 1, 2 * L + 3)))
                        and all(tape.get(h + 1 + i, 0) == (Z >> (i // 5) & 1 if i % 5 == 0 else 0) for i in range(max(hi - h + 1, 5 * Z.bit_length())))):
                    print(f"step {k}: (L, Z) = {want}"); found += 1; want = rebuild(*want)
            t = T[q][tape.get(h, 0)]; tape[h] = t[0]; h += t[1]; q = t[2]
        print(f"{found} numbers of the map found on the tape, in order; the next one is {want}")
    elif cmd == "run":
        s = START; t = time.time()
        for k in range(1, n + 1):
            s = rebuild(*s)
            if s is None: print("only the digits 0 and 1 at rebuild", k); return
            assert s[1] & 1 and s[1] >> (s[0] + 1) == 0
        print(f"{n} rebuilds, L = {s[0]}, {time.time() - t:.0f} s")
    elif cmd == "queue":
        out = subprocess.run([sys.argv[2], str(n), "list"], capture_output=True, text=True).stdout.split()
        s = START
        for k in range(n):
            s = rebuild(*s)
            if int(out[k]) != s[0]: sys.exit(f"different at rebuild {k + 1}")
        print(f"the same L after each of {n} rebuilds")
    elif cmd == "cycles":
        end = {}; c = Counter(); js = {}
        for Z in range(-1, -n - 1, -2):
            path = []; z = Z
            while z not in end and z not in path: path.append(z); z = F(z)[0]
            if z not in end:
                cyc = path[path.index(z):]; js[min(cyc)] = [F(x)[1] for x in cyc]
                for x in cyc: end[x] = min(cyc)
            for x in path: end.setdefault(x, end[z])
            c[end[Z]] += 1
        for z in js: print(f"cycle through {z}: length {len(js[z])}, j = {js[z]}; reached from {c[z]} of the numbers")
    elif cmd == "low":
        c = Counter(); first = {}
        for w in itertools.product((0, 1), repeat=n // 2 - 1):
            Z = 1 + sum(x << (2 * i + 2) for i, x in enumerate(w)) + (1 << n); assert digits_low(Z)
            assert rebuild(n, Z) is None
            r = after_low(n, Z); c[r] += 1; first.setdefault(r, Z)
        print(f"L = {n}: {dict(c)}; first of each: {first}")


if __name__ == "__main__":
    main()

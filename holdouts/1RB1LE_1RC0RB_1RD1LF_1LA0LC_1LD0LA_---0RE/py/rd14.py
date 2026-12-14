"""The Lean reading `rd` and rebuild `mac` (lean/ReadWalk.lean, lean/RebuildComplete.lean) transliterated to Python,
to compare `mac` with the closed map (py/closed.py) on many states and to see where `rebuild_complete` applies in the
long run of the map.

Lists of digits are lowest first, as in Lean (`val [b0, b1, ...] = b0 + 2 b1 + ...`).  Headers are given by their
flags 0..3 (hdr0..hdr3 = `0110101 a 1 b 1` with 2a + b).

usage: python3 rd14.py random COUNT MAXDIGITS SEED    mac against closed.step on random states
       python3 rd14.py run T                          T steps of the map from blank tape with whole numbers: is mac
                                                      defined at every step (counter written with n + 1 digits), and
                                                      equal to closed.step?
       python3 rd14.py fast T                         the same definedness test along closed.py's fast run (T up to
                                                      10^8, 13 min): the reading never reaches the top of the counter
"""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import closed


def val(L):
    return sum(1 << i for i, d in enumerate(L) if d)


def pz(T, i):
    """0^z 1 at T[i:] -> (z, index after the 1)"""
    j = i
    while j < len(T) and not T[j]: j += 1
    return None if j >= len(T) else (j - i, j + 1)


def pj(T, i):
    """1^j 0 0^z 1 at T[i:] -> (j, z, index after the 1)"""
    j = i
    while j < len(T) and T[j]: j += 1
    if j >= len(T): return None
    p = pz(T, j + 1)
    return None if p is None else (j - i, p[0], p[1])


def trp(i, b):
    return [b] * (3 * i)


SK = {False: [False, True, False], True: [False, False, False]}


def rd(f, A, T, i=0):
    """rd (fuel unbounded) from the K1-configuration with flags f, A and the top part T[i:]: (H, A', end index, P, M, C)
    with the junction's top part T[end:], or None.  P, M, C compose as RdRes.after."""
    stages = []
    while True:
        w = len(A); h = w // 2; fill = (1 << w) - 1 - val(A)
        if w % 2 == 1:
            if i >= len(T): return None
            x = T[i]; p = pj(T, i + 1)
            if p is None: return None
            res = (1 if x else 0, p[0], p[1], p[2], 3 * h + 4, (1 << (3 * h + 4)) * fill, val([x] + trp(h, True) + SK[f]))
            break
        if i + 1 < len(T) and not T[i] and T[i + 1]:
            stages.append((3 * h + 3, (1 << (3 * h + 3)) * fill, val(trp(h, True) + SK[f])))
            f = True; A = []; i += 2; continue
        if i + 1 < len(T) and not T[i] and not T[i + 1]:
            p = pz(T, i + 2)
            if p is None: return None
            z, i2 = p
            if w == 0: stages.append((3, 8, 7) if f else (3, 0, 1))
            else: stages.append((3 * h + 3, (1 << (3 * h + 3)) * fill, val([False] + trp(h - 1, True) + [True, True] + SK[f])))
            f = True; A = [True] + [False] * z; i = i2; continue
        if i + 1 < len(T) and T[i]:
            y = T[i + 1]; p = pj(T, i + 2)
            if p is None: return None
            res = (2 if y else 3, p[0], p[1], p[2], 3 * h + 4, (1 << (3 * h + 4)) * fill, val([False] + trp(h, True) + SK[f]))
            break
        return None
    H, j, z, end, P, M, C = res
    for P1, M1, C1 in reversed(stages):        # RdRes.after P1 M1 C1 r
        M = M + (1 << P) * M1; C = (1 << P) * C1 + C; P = P1 + P
    return H, [False] * j + [True] + [False] * z, end, P, M, C


def mac(a, b, n, N):
    """mac a b n N for the digit list N: (flags', n', X, M), the next counter being X - M, or None"""
    if a == 0:
        if b == 0:
            if False not in N: return None
            return 2, n + 1, val(N) + (1 << (n + 1)), 0
        if pj(N, 0) is None: return None
        return 3, n + 1, val(N) + (1 << (n + 1)), 0
    if b == 1: r = rd(False, [], N, 0)
    else:
        k = 0
        while k < len(N) and N[k]: k += 1
        if k >= len(N): return None
        r = rd(False, [False] * (k + 1), N, k + 1)
    if r is None: return None
    H, A, end, P, M, C = r
    T = N[end:]
    if len(T) < 3: return None
    return H, n + P, val(A + [True] + T) + (1 << P) * ((1 << n) - 1) + C, M


def digits(N, w):
    return [bool((N >> i) & 1) for i in range(w)]


def reach(a, b, L):
    """how the Lean rebuild at flags a, b reads the low digits L: the index after the junction's start (eat), 1 (copy
    that finds what it needs), or None if it runs past the end of L.  mac is defined iff this is at most n + 1 - 3 for
    the whole counter (every way rd, pz, pj, p0 fail is running off the end of the list)."""
    if a == 0:
        if b == 0: return 1 if False in L else None
        return 1 if pj(L, 0) is not None else None
    if b == 1: r = rd(False, [], L, 0)
    else:
        k = 0
        while k < len(L) and L[k]: k += 1
        if k >= len(L): return None
        r = rd(False, [False] * (k + 1), L, k + 1)
    return None if r is None else r[2]


def fast(T):
    """closed.fast_run with the test of reach(): before each step the known low part is extended (by the isolated 1s
    above it) until the Lean reading ends inside it; the step is not covered if it ends within 3 digits of the top."""
    import array
    st = closed.exact_states(2); a, b, n, N = st[1]
    low = N; tp = n; q = array.array("H"); qh = 0; big = {}; worst = None
    def pull():
        nonlocal qh, tp, low
        if qh >= len(q): return False
        g = q[qh]; g = big.pop(qh) if g == 0 else g
        qh += 1; tp += g; low |= 1 << tp
        return True
    for t in range(T):
        while True:
            e = reach(a, b, digits(low, tp + 1))
            if e is not None and e <= tp + 1 - 3: break
            if not pull():
                return t, n, False, worst
        spare = n + 1 - e
        if a == 1 and (worst is None or spare < worst[0]): worst = (spare, t, n)
        if a == 0:
            g = 1; n += 1; a = 1
        else:
            while True:
                s, a2, b2, d = closed.eat(b, low)
                if low.bit_length() >= s + d.bit_length() + 4: break
                if not pull(): return t, n, False, worst
            n2 = n + 3 * s // 2 + 1
            low = (low >> s) - d; tp -= s; g = n2 - (n - s); n = n2; a, b = a2, b2
        if g < 65536: q.append(g)
        else: big[len(q)] = g; q.append(0)
        if t & 0xfff == 0 and qh > (1 << 24):
            big = {i - qh: v for i, v in big.items()}; q = q[qh:]; qh = 0
    return T, n, True, worst


def main():
    cmd = sys.argv[1]
    if cmd == "random":
        cnt, B, seed = int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
        rnd = random.Random(seed); agree = both = only_closed = only_lean = bad = 0
        for _ in range(cnt):
            w = rnd.randint(8, B); a, b = rnd.randint(0, 1), rnd.randint(0, 1)
            N = (1 << (w - 1)) | rnd.getrandbits(w - 1)
            if rnd.random() < 0.5:   # sparse counters, like those of the run
                N = (1 << (w - 1)) | rnd.getrandbits(rnd.randint(2, w // 2)) | (1 << rnd.randrange(w)) | (1 << rnd.randrange(w)) | (1 << rnd.randrange(w))
            n = w - 1
            e = closed.step(a, b, n, N); g = mac(a, b, n, digits(N, w))
            if g is None:
                if e is None: both += 1
                else: only_closed += 1
                continue
            if e is None: only_lean += 1; continue
            if (g[0], g[1], g[2] - g[3]) == (2 * e[0] + e[1], e[2], e[3]): agree += 1
            else: bad += 1; print("differs", a, b, n, bin(N))
        print(f"{cnt} random states (counters of up to {B} digits written with n + 1 digits): mac agrees with closed.step "
              f"on {agree}, undefined in both on {both}, defined only in closed.py on {only_closed} (walk near the top), "
              f"only in mac on {only_lean}; {bad} differ")
        sys.exit(1 if bad else 0)
    if cmd == "run":
        T = int(sys.argv[2]); st = closed.exact_states(2)
        a, b, n, N = st[1]; undefined = 0; first = None; minspare = None; bad = 0
        for t in range(T):
            L = digits(N, n + 1)
            g = mac(a, b, n, L); e = closed.step(a, b, n, N)
            if g is None:
                undefined += 1; first = first if first is not None else t
            elif e is None or (g[0], g[1], g[2] - g[3]) != (2 * e[0] + e[1], e[2], e[3]): bad += 1
            if e is None: break
            a, b, n, N = e
        print(f"{T} macro steps from blank tape (from the state after the first rebuild), counters written with n + 1 "
              f"digits: mac undefined at {undefined} (first at step {first}), differs from closed.step at {bad}; n = {n}")
        sys.exit(1 if undefined or bad else 0)
    if cmd == "fast":
        T = int(sys.argv[2]); t, n, ok, worst = fast(T)
        if ok: print(f"{T} macro steps from blank tape (after the first rebuild): the Lean reading ends at least 3 digits "
                     f"below the top at every step, so mac is defined; fewest digits left above an eat's reading: "
                     f"{worst[0]} (step {worst[1]}, n = {worst[2]}); final n = {n}")
        else: print(f"the Lean reading reaches the top of the counter at step {t} (n = {n})")
        sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()

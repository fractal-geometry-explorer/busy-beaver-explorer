"""Every digit of the wall counter with its exact length, merge after merge.

    python3 -B exact_merges.py run CYCLE FILE     follow the full tape to this cycle (FILE keeps the state; run again to go on)
    python3 -B exact_merges.py log FILE           the merges so far, and how long each took
    python3 -B exact_merges.py stretches FILE     the evenly spaced stretches of the tape, every length checked
    python3 -B exact_merges.py maps FILE          what each merge does to the times at which the digits behind it run out
    python3 -B exact_merges.py check [SWEEPS]     single sweeps of the C++ engine against digits.py

The start is the base tape of bottom.py (4.79e63 steps).  Between two merges every 14 cycles do the same thing to all digits, so
those stretches are one formula on whole numbers.  A merge is run on the full tape by ../c/wall.cpp, which keeps every run as an
exact whole number.  It has no rules of its own for walls: it asks for each rule here, and symtm.py derives it from the machine.
"""
import ctypes as C, os, pickle, subprocess, sys, tempfile, time
from fractions import Fraction as Q
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import bottom as B
from bottom import E, Run
S, symtm = E.S, E._symtm
CODE, ENDS = ["W0", "W1", "W2", "W3", "U", "S", "T"], ["E", "E3"]
HOME, NEW, KA = 4824757, Q(11734, 3), Q(15250103, 3)     # last digit; life and offset of a new digit


def rule(key):
    """One sweep on a window: 'o ...' the new window, 't' the head leaves the window, 'H' a halt."""
    pre, rest = key.split(" ", 1); ds, last = rest.split("| "); last, end = last.split()
    def rd(t, v): return (int(t[1:]), v) if t[0] == "b" else (int(t), None)
    ds = [(CODE[int(t[0])],) + rd(t[2:], "v%d" % i) for i, t in enumerate(ds.split())]; l = rd(last, "z")
    try:
        c = symtm.run(S.m, S.build(pre == "0", ds, l, ENDS[int(end)]), S.sample, max_moves=50000, rotate=True)
        it = S.interpret(c, [v for _, _, v in ds if v] + (["z"] if l[1] else []))
    except symtm.TouchContext: return "t"
    except symtm.Halted: return "H"
    except (symtm.NeedSplit, RuntimeError) as e: return "x " + str(e)
    if not it: return "t"
    _, nd, nl, ne, _ = it
    def lin(q): return "%d %d " % (q[0], len(q[1])) + "".join("%d %d " % (-1 if v == "z" else int(v[1:]), a) for v, a in q[1].items())
    return "o %d %d " % (len(nd), ENDS.index(ne)) + "".join("%d " % CODE.index(w) + lin(q) for w, q in nd) + lin(nl)


class Tape:
    def __init__(s):
        src = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "c", "wall.cpp"); d = tempfile.mkdtemp()
        subprocess.check_call(["g++", "-O3", "-march=native", "-shared", "-fPIC", "-o", d + "/libwall.so", src])
        s.lib = C.CDLL(d + "/libwall.so"); os.remove(d + "/libwall.so"); os.rmdir(d)
        s.lib.wc_new.restype = C.c_void_p; s.lib.wc_size.restype = s.lib.wc_bytes.restype = C.c_size_t; s.lib.wc_info.restype = C.c_uint64
        def ask(key): s.hold = C.create_string_buffer(rule(key.decode()).encode()); return C.addressof(s.hold)
        s.ask = C.CFUNCTYPE(C.c_void_p, C.c_char_p)(ask); s.h = C.c_void_p(s.lib.wc_new(s.ask))
    def load(s, D, L, end):
        def f(x): k = (x.bit_length() + 7) // 8; return x.to_bytes(k, "little"), C.c_size_t(k)
        s.lib.wc_clear(s.h, ENDS.index(end), *f(L))
        for w, r in D: s.lib.wc_push(s.h, CODE.index(w), *f(r))
    def get(s, i):
        n = s.lib.wc_bytes(s.h, C.c_size_t(i)); b = C.create_string_buffer(n + 1); w = s.lib.wc_get(s.h, C.c_size_t(i), b)
        return w, int.from_bytes(b.raw[:n], "little")
    def state(s):
        n = s.lib.wc_size(s.h); return [(CODE[w], r) for w, r in map(s.get, range(n))], s.get(n)[1], ENDS[s.lib.wc_info(s.h, 3)]


def steady(v):
    """All blocks of 14 cycles before the next digit runs out.  v[j] is the run of digit j+2."""
    lo = min(r.bit_length() - 2 * (j + 1) for j, r in enumerate(v))
    life = min(Q(r, 4 ** (j + 1)) for j, r in enumerate(v) if r.bit_length() - 2 * (j + 1) <= lo + 1)
    m = max(0, min(int((life - 25) // 14), 278))          # 278: a new digit does not run out within this stretch either
    v = [r - (14 * m << 2 * (j + 1)) for j, r in enumerate(v)]
    for q in range(m): v.append(int(4 ** (len(v) + 1) * (NEW - 14 * (m - 1 - q)) + KA))
    return v, 14 * m


def merge(t, v, stop=45):
    """Cycle by cycle until the tape is in the resting shape and no digit is about to run out."""
    n = len(v) + 2
    t.load([("W0", 0), ("U", 0)] + [("U", x) for x in v] + [("W1", (4608 << 2 * (n - 1)) + HOME)], 1, "E3")
    c = t.lib.wc_merge(t.h, C.c_uint64(stop), 20000); assert c > 0, c
    return [t.get(i)[1] for i in range(2, t.lib.wc_size(t.h) - 1)], c


def lives(v):
    cut = [max(0, r.bit_length() - 200) for r in v]
    return [float(Q(r >> c) * Q(2) ** (c - 2 * (j + 1))) for j, (r, c) in enumerate(zip(v, cut))]


def run(target, name):
    if os.path.exists(name): T, v, n, log = pickle.load(open(name, "rb"))
    else: T, v, n, log = 0, [x for _, x in B.base().D[2:-1]], 0, []
    t = Tape()
    while T < target:
        x = time.time(); v, a = steady(v); v, c = merge(t, v); T += a + c; n += 1
        log.append((n, T, c, len(v) + 3, lives(v), [r & 0xffff for r in v], time.time() - x))
        with open(name + ".tmp", "wb") as f: pickle.dump((T, v, n, log), f)
        os.replace(name + ".tmp", name); print("merge %d, cycle %d, %d digits, %.0f s" % (n, T, len(v) + 3, time.time() - x), flush=True)


def stretches(name):
    """Longest stretches in which every run is 4 * (the run before) + spacing * 4^(j+2) - 15250103, exactly."""
    T, v, _, _ = pickle.load(open(name, "rb")); L = lives(v); g = []
    for j in range(len(v) - 1):
        s, r = divmod(v[j + 1] - 4 * v[j] + KA.numerator, 4 ** (j + 2))
        if r: continue
        if g and g[-1][2] == s and g[-1][1] == j: g[-1][1] = j + 1
        else: g.append([j, j + 1, s])
    for a, b, s in g: print("digits %5d to %5d  spacing %16d cycles  the first runs out at cycle %.1f" % (a + 2, b + 2, s, T + L[a]))
    print("cycle %d: %d stretches hold %d of %d digits" % (T, len(g), len(set(j for a, b, _ in g for j in range(a, b + 1))), len(v)))


def maps(name):
    """Find, for every merge, stretches of digits with new time = c + 4^s * (old time - c).  A stretch may be moved by some places."""
    log = pickle.load(open(name, "rb"))[3]
    for (_, T0, _, _, l0, r0, _), (n, T, c, _, l1, _, _) in zip(log, log[1:]):
        old = [x + T0 for x in l0] + [T0 + 14 * (q + 1) + float(NEW) for q in range((T - c - T0) // 14)]; new = [x + T for x in l1]
        x = min(range(len(old)), key=old.__getitem__); d = old[x]; j = x + 1; seg = []
        one = all(i - 1 < len(new) and abs(new[i - 1] - d - 4 * (old[i] - d)) <= 1e-9 * abs(new[i - 1]) + 1e-3 for i in range(j, len(old)))
        def good(j, sh, s, k): return all(0 <= i + sh and i + sh + 1 < len(new) and i + 1 < len(old) and
            abs(new[i + sh + 1] - new[i + sh] - 4.0 ** s * (old[i + 1] - old[i])) <= 1e-9 * abs(new[i + sh]) + 1e-3 for i in range(j, j + k))
        while j < len(old) - 3 and not one:
            hit = min(((abs(sh), sh, s) for sh in range(-30, 31) for s in range(14) if good(j, sh, s, 3)), default=None)
            if not hit: j += 1; continue
            _, sh, s = hit; a = j
            while good(j, sh, s, 1): j += 1
            seg.append((a - x, j - x, s, (new[a + sh] - 4.0 ** s * old[a]) / (1 - 4.0 ** s) - d if s else 0)); j += 1
        print("merge %2d, run of the digit mod 4: %s, out at cycle %.2f, %d digits behind: " % (n, r0[x] % 4 if x < len(r0) else "?", d, len(old) - x - 1)
              + ("all times times 4 from there" if one else ", ".join("%d-%d: 4^%d from %+.1f" % q for q in seg)))


def check(sweeps):
    r = B.base(); r.jumps = False; t = Tape(); t.load(r.D, r.L, r.end)
    for k in range(sweeps):
        r.step(); assert t.lib.wc_step(t.h) == 0 and t.state() == (list(r.D), r.L, r.end), k
    print("%d sweeps, every length equal" % sweeps)


if __name__ == "__main__":
    a = sys.argv[1:]
    if a[:1] == ["run"] and len(a) == 3: run(int(a[1]), a[2])
    elif a[:1] == ["log"] and len(a) == 2:
        for n, T, c, d, _, _, s in pickle.load(open(a[1], "rb"))[3]: print("%3d  cycle %6d  merge of %3d cycles  %5d digits  %4.0f s" % (n, T, c, d, s))
    elif a[:1] == ["stretches"] and len(a) == 2: stretches(a[1])
    elif a[:1] == ["maps"] and len(a) == 2: maps(a[1])
    elif a[:1] == ["check"]: check(int(a[1]) if len(a) > 1 else 3000)
    else: print(__doc__)

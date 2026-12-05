"""Run the event map `next` of lean/EvState.lean exactly, in Python.

The map is read off the Lean file itself (its if/then/else tree is turned into Python), so this runs the map
that `halts_iff` is about, not a re-implementation.  Shapes are numbered as in Lean (k0 .. k12); s0 = k0 0 0 0 0 0.

usage:
  python3 orbit.py orbit N          the first N events (large numbers shown by their digit count)
  python3 orbit.py runout J [T]     run-out experiment: T orbit states of shape k4 (counter about 1.3e11) with
                                    the first counter replaced by J, each run until it halts or 3J+400 events
  python3 orbit.py sample J N        N run-outs from random 400-bit n, p and last counter with the first counter J
                                    (4 processes); the fraction that halts
  python3 orbit.py bits J K [T]     does the outcome of a run-out depend only on n, p mod 2^K?  (pairs of states
                                    that agree mod 2^K, counted when their outcomes differ)
"""
import os, re, sys, random

_HERE = os.path.dirname(os.path.abspath(__file__))
LEAN = os.path.join(_HERE, "..", "..", "lean", "EvState.lean")


def _args(s):
    out, d, cur = [], 0, ""
    for ch in s:
        if ch == "(":
            if d:
                cur += ch
            d += 1
        elif ch == ")":
            d -= 1
            if d:
                cur += ch
            else:
                out.append(cur)
                cur = ""
        elif d:
            cur += ch
    return out


def load_next(path=LEAN):
    """Python source of `next` from the Lean definition; returns the function nxt(k, args) -> (k', args') | None.
    Lean's truncated subtraction never goes below 0 on a branch the guards allow, so `-` is kept."""
    src = open(path).read()
    body = src[src.index("def next"):src.index("def Rel")].split("\n")[1:]
    ex = lambda e: e.replace(" / ", " // ")
    py, first, base = ["def nxt(k, a):"], True, 0
    for l in body:
        if not l.strip():
            continue
        ind, t = len(l) - len(l.lstrip()), l.strip()
        m = re.match(r"\| \.k(\d+) (.*) =>", t)
        if m:
            names = m.group(2).split()
            py.append(f"    {'if' if first else 'elif'} k == {m.group(1)}:")
            py.append(f"        {', '.join(names)}{',' if len(names) == 1 else ''} = a")
            first, base = False, ind
            continue
        pi = " " * (8 + ind - base - 2)
        if t.startswith("if "):
            c = re.sub(r"(?<![<>=!])=(?!=)", "==", t[3:-5])
            py.append(pi + "if " + ex(c) + ":")
        elif t == "else":
            py.append(pi + "else:")
        elif t == "none":
            py.append(pi + "return None")
        else:
            m = re.match(r"some \(\.k(\d+) (.*)\)$", t)
            py.append(pi + f"return ({m.group(1)}, ({', '.join(ex(x) for x in _args(m.group(2)))},))")
    env = {}
    exec("\n".join(py), env)
    return env["nxt"]


nxt = load_next()
S0 = (0, (0, 0, 0, 0, 0))


def show(a):
    return [x if x < 10 ** 13 else f"~{len(str(x))}d" for x in a]


def orbit_states(n):
    s, out = S0, []
    for _ in range(n):
        if s is None:
            break
        out.append(s)
        s = nxt(*s)
    return out, s


def runout(a, J):
    """k4 state a with its first counter set to J: 1 if it halts within 3J+400 events, else 0."""
    st = (4, (a[0], a[1], J, a[3]))
    for _ in range(3 * J + 400):
        st = nxt(*st)
        if st is None:
            return 1
    return 0


def _sample(args):
    J, seed = args
    r = random.Random(seed)
    n, p, w = (r.getrandbits(400) | 1 << 399 for _ in range(3))
    return runout((n, p, J, w), J)


def k4_states(T):
    sts, _ = orbit_states(100 + 5 * T)
    return [a for i, (k, a) in enumerate(sts) if i > 100 and k == 4][:T]


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "orbit"
    if cmd == "orbit":
        sts, last = orbit_states(int(sys.argv[2]) if len(sys.argv) > 2 else 100)
        for i, (k, a) in enumerate(sts):
            print(i, f"k{k}", show(a))
        print("next:", "none (halt)" if last is None else f"k{last[0]}")
    elif cmd == "runout":
        J = int(sys.argv[2])
        T = int(sys.argv[3]) if len(sys.argv) > 3 else 681
        r = [runout(a, J) for a in k4_states(T)]
        print(f"J = {J}: {sum(r)} of {len(r)} run-outs halt ({sum(r) / len(r):.3f})")
    elif cmd == "sample":
        import multiprocessing
        J, N = int(sys.argv[2]), int(sys.argv[3])
        with multiprocessing.Pool(4) as pool:
            r = pool.map(_sample, [(J, J * 10 ** 6 + s) for s in range(N)], chunksize=200)
        q = sum(r) / N
        print(f"J = {J}: {sum(r)} of {N} halt ({q:.4f} +- {2 * (q * (1 - q) / N) ** 0.5:.4f})")
    elif cmd == "bits":
        J, K = int(sys.argv[2]), int(sys.argv[3])
        T = int(sys.argv[4]) if len(sys.argv) > 4 else 300
        rnd, diff = random.Random(K), 0
        for a in k4_states(T):
            b = (a[0] + (rnd.randrange(1, 10 ** 20) << K), a[1] + (rnd.randrange(1, 10 ** 20) << K), a[2], a[3])
            diff += runout(a, J) != runout(b, J)
        print(f"J = {J}, K = {K}: {diff} of {T} pairs agreeing mod 2^{K} end differently")

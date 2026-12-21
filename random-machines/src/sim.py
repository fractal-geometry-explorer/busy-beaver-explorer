import random, sys, time

def rand_machine(N, rng):
    # each of 2N transitions: one of 4N+1 options (write, move, next) or HALT
    T = []
    for _ in range(2 * N):
        r = rng.randrange(4 * N + 1)
        T.append(None if r == 4 * N else (r & 1, 1 if (r >> 1) & 1 else -1, r >> 2))
    return T

def run(T, limit, rng_z):
    tape = {}
    pos, st = 0, 0
    # Zobrist hashing for exact cycle detection
    zt = {}
    def z(p):
        v = zt.get(p)
        if v is None:
            v = zt[p] = rng_z.getrandbits(64)
        return v
    h = 0
    seen = set()
    hist = []          # head position per step
    rec = {1: {}, -1: {}}   # side -> state -> list of (t, p, snapshot)
    hi = lo = 0
    W = 300
    for t in range(limit):
        key = (h ^ (st * 0x9E3779B97F4A7C15) ^ (pos * 0xC2B2AE3D27D4EB4F)) & ((1 << 64) - 1)
        if key in seen:
            return "cycler", t
        seen.add(key)
        # translated-cycler check at record positions
        side = 0
        if pos > hi: hi = pos; side = 1
        elif pos < lo: lo = pos; side = -1
        if side:
            snap = tuple(tape.get(pos - side * i, 0) for i in range(W))
            lst = rec[side].setdefault(st, [])
            for (t1, p1, s1) in lst[-20:]:
                seg = hist[t1:t]
                ext = (p1 - min(seg)) if side == 1 else (max(seg) - p1)
                if ext < W and s1[:ext + 1] == snap[:ext + 1]:
                    return "translated", t
            lst.append((t, pos, snap))
        hist.append(pos)
        sym = tape.get(pos, 0)
        tr = T[2 * st + sym]
        if tr is None:
            return "halt", t
        w, mv, nx = tr
        if w != sym:
            h ^= z(pos)
            tape[pos] = w
        pos += mv
        st = nx
    return "undecided", limit

def main():
    rng = random.Random(1)
    rz = random.Random(2)
    plan = [(2, 2000), (5, 2000), (10, 2000), (30, 2000), (100, 2000),
            (300, 1000), (1000, 1000), (3000, 500), (10000, 500), (100000, 300)]
    print(f"{'N':>7} {'n':>5} {'halt':>6} {'cycler':>7} {'transl':>7} {'undec':>6}  median steps to decide")
    for N, n in plan:
        c = {"halt": 0, "cycler": 0, "translated": 0, "undecided": 0}
        steps = []
        for _ in range(n):
            res, t = run(rand_machine(N, rng), 20000, rz)
            c[res] += 1
            if res != "undecided": steps.append(t)
        steps.sort()
        med = steps[len(steps) // 2] if steps else None
        print(f"{N:>7} {n:>5} {c['halt']/n:6.3f} {c['cycler']/n:7.3f} {c['translated']/n:7.3f} {c['undecided']/n:6.3f}  {med}", flush=True)

main()

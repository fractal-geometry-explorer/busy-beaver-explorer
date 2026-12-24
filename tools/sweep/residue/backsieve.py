#!/usr/bin/env python3
"""backsieve.py: rule out halting levels of the tripling-against-thresholds maps by walking backwards.

Three holdouts have a one-number map of the same shape.  With thresholds th(j) = P*2^j - q*j - r, a value n
strictly between th(j) and th(j+1) ("level j") goes to

    n  ->  3n - u*2^j + v*j + w,

and the machine halts exactly when the orbit lands on a threshold th(t).  Forwards the map cannot be followed by
residues (residue_screen.py: each event reads 0.9 bits of leading digits).  Backwards it can: a value has at most
one predecessor per level, (n + u*2^j - v*j - w)/3, which must be an integer strictly inside level j.  Starting from
th(t), every node of the backward path is

    (a*2^t - b*t - c) / (3^d * 2^e)        with small integers a, b, c,

so the divisibility by 3 at step d needs only 2^t mod 3^(d+1) (modular exponentiation), and the level test only
the leading coefficient a.  One path costs a few operations on numbers of a hundred bits, whatever t is.

A halt on th(t) needs the backward path from th(t) to reach the start of the orbit, which is at least
(t - 6)/3 steps away (a step goes down at most 3 levels; none seen goes down more than 1).  The paths found die
after at most 43 steps, so `scan LO HI` proves: no threshold th(t) with LO <= t < HI is on the orbit.  This rests on
the closed form of the map, which for two of the three machines is checked against the Lean map, not proved.

usage:
    python3 backsieve.py check [N]            every map: the residue walk against exact integers for 400 <= t < N
                                              (default 2000), and the predecessor formula against the forward map
    python3 backsieve.py scan NAME LO HI      depth histogram of the backward paths from th(t), LO <= t < HI
    python3 backsieve.py scanall HI [PROCS [NAME ...]]   maps (default all) from t = 400 to HI on PROCS processes
                                              (default 4); 10^8 takes 5 minutes per map
"""
import collections
import sys
import time

# name: (machine, P, q, r, u, v, w, start, source)
MAPS = {
    "re": ("1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE", 10, 1, 7, 20, 3, 17, 7,
           "tools/sweep/maps module, accel: n -> 3n - 2c_i + i + 3, c_i = 10*2^i - i - 7, halt on c_(i+1); the orbit\n"
           "of 1 reaches 7 in one step, and from 7 on every level is at least 0"),
    "lc": ("1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE", 10, 2, 10, 20, 6, 24, 22,
           "tools/sweep/maps module, accel: N -> 3N + 24 + 6j - 20*2^j, halt on N = 10*2^j - 2j - 10"),
    "ld": ("1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE", 5, 1, 6, 10, 3, 14, 4,
           "its README: P(n) -> P(3n - 10*2^k + 3k + 14) for h_k < n < h_(k+1), h_k = 5*2^k - k - 6, halt on h_k"),
}
DROP = 3            # levels tried below the current one at each backward step


def th(m, j):
    _, p, q, r = m[:4]
    return p * 2 ** j - q * j - r if j >= 0 else -1


def forward(m, n):
    """One step of the map, or None on a threshold."""
    _, p, q, r, u, v, w = m[:7]
    j = max(0, n.bit_length() - p.bit_length() - 1)
    while th(m, j + 1) <= n:
        j += 1
    while j > 0 and th(m, j) > n:
        j -= 1
    if n == th(m, j) or n == th(m, j + 1):
        return None
    return 3 * n - u * 2 ** j + v * j + w


def pred_exact(m, n, lv):
    """The predecessors (value, level) of n among the levels lv, lv-1, ..., lv-DROP."""
    _, p, q, r, u, v, w = m[:7]
    out = []
    for j in range(lv, max(-1, lv - DROP - 1), -1):
        t = n + u * 2 ** j - v * j - w
        if t % 3 == 0 and th(m, j) < t // 3 < th(m, j + 1):
            out.append((t // 3, j))
    return out


def depth_exact(m, t):
    n, lv, d = th(m, t), t, 0
    while True:
        ps = pred_exact(m, n, lv)
        assert len(ps) <= 1, (t, d)
        if not ps:
            return d
        n, lv = ps[0]
        d += 1


def gt(a1, l1, a2, l2, t):
    """a1*2^t - l1 > a2*2^t - l2, for |l| far below 2^t."""
    if a1 != a2:
        assert max(abs(l1), abs(l2)).bit_length() + 8 < t
        return a1 > a2
    return l1 < l2


def depth_mod(m, t):
    """depth_exact for t >= 400, on the coefficients only.  Node * 3^d * 2^e = a*2^t - (b*t + c)."""
    _, p, q, r, u, v, w = m[:7]
    a, b, c, d, e, s0 = p, q, r, 0, 0, 0
    while True:
        found = None
        for s in range(s0, s0 + DROP + 1):                 # predecessor in level j = t - s
            big = max(e, s)
            a2 = a * 2 ** (big - e) + 3 ** d * u * 2 ** (big - s)
            b2 = b * 2 ** (big - e) + 3 ** d * 2 ** big * v
            c2 = c * 2 ** (big - e) + 3 ** d * 2 ** big * (w - v * s)
            mod = 3 ** (d + 1)
            if (a2 * pow(2, t, mod) - b2 * t - c2) % mod:
                continue
            j, scale, low = t - s, mod * 2 ** big, b2 * t + c2
            lead = p * mod * 2 ** (big - s)
            if gt(a2, low, lead, scale * (q * j + r), t) and gt(2 * lead, scale * (q * (j + 1) + r), a2, low, t):
                assert found is None, (t, d)
                found = (a2, b2, c2, big, s)
        if found is None:
            return d
        a, b, c, e, s0 = found
        d += 1


def module_accel(machine):
    """The accel of the machine's module in tools/sweep/maps, or None."""
    import importlib
    import os
    sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    try:
        return importlib.import_module("maps.m_" + machine.replace("---", "ZZZ")).accel
    except ImportError:
        return None


def check(n=2000):
    ok = True
    for name, m in MAPS.items():
        acc, x, same = module_accel(m[0]), m[7], 0
        for _ in range(2000 if acc else 0):                # forward() is the module's map
            y = acc((x,))[0][0]
            ok = ok and forward(m, x) == y
            x, same = y, same + 1
        print(f"{name}: forward map equals the tools/sweep/maps module on {same} orbit steps"
              if acc else f"{name}: no module in tools/sweep/maps (closed form from the README)")
        # the predecessor formula inverts the forward map along the real orbit
        x, steps = m[7], 0
        for _ in range(300):
            y = forward(m, x)
            assert y is not None
            if x > th(m, 8):
                lv = 0
                while th(m, lv + 1) < y:
                    lv += 1
                ps = pred_exact(m, y, lv)
                ok = ok and [v for v, _ in ps] == [x]
                steps += 1
            x = y
        bad = sum(depth_exact(m, t) != depth_mod(m, t) for t in range(400, n))
        ok = ok and bad == 0
        print(f"{name} {m[0]}: predecessor formula inverts {steps} orbit steps; residue walk against exact "
              f"integers for 400 <= t < {n}: {bad} mismatches")
    print("check passed" if ok else "check FAILED")
    return 0 if ok else 1


def scan(name, lo, hi):
    m, hist, best, t0 = MAPS[name], collections.Counter(), (0, 0), time.time()
    for t in range(lo, hi):
        d = depth_mod(m, t)
        hist[d] += 1
        if d > best[0]:
            best = (d, t)
    return {"map": name, "machine": m[0], "lo": lo, "hi": hi, "hist": sorted(hist.items()), "deepest": best,
            "seconds": round(time.time() - t0, 1)}


def _job(args):
    return scan(*args)


def scanall(hi, procs=4, names=None):
    import json
    from multiprocessing import Pool
    out = {}
    with Pool(procs) as pool:
        for name in names or list(MAPS):
            m = MAPS[name]
            cuts = [400 + (hi - 400) * k // procs for k in range(procs + 1)]
            parts = pool.map(_job, [(name, cuts[k], cuts[k + 1]) for k in range(procs)])
            hist = collections.Counter()
            for p in parts:
                hist.update(dict(p["hist"]))
            deepest = max(tuple(p["deepest"]) for p in parts)
            need = (400 - 6) // DROP
            out[name] = {"machine": m[0], "lo": 400, "hi": hi, "hist": sorted(hist.items()),
                         "deepest_path": deepest[0], "at_t": deepest[1],
                         "seconds": round(sum(p["seconds"] for p in parts), 1)}
            print(f"{name} {m[0]}: 400 <= t < {hi:,}: deepest backward path {deepest[0]} steps (t = {deepest[1]:,}); "
                  f"a halt needs more than {need}: {'none possible' if deepest[0] < need else 'CHECK'}", flush=True)
    print(json.dumps(out))
    return 0


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else "check"
    if cmd == "check":
        sys.exit(check(int(sys.argv[2]) if len(sys.argv) > 2 else 2000))
    elif cmd == "scan":
        print(scan(sys.argv[2], int(sys.argv[3]), int(sys.argv[4])))
    elif cmd == "scanall":
        sys.exit(scanall(int(float(sys.argv[2])), int(sys.argv[3]) if len(sys.argv) > 3 else 4, sys.argv[4:]))

"""1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA--- runs the counter-list rule of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---.

Found by the carry screen (tools/py/bbtools/levgram.py): both machines give the same carry statistics.  Checked
here cell by cell: from each sweep start of this machine (D on the leftmost cell), mirror the tape; one visit of the
other machine (A at the right end on blank) gives exactly the mirror of this machine's next sweep start.  So this
machine's run is the other machine's visit map started from another tape (the two runs differ only in the far-end
leftovers of their first steps), and the other machine's exact rule (its py/counters.py, Lean ordinary_visit for
the ordinary visits) and its accelerator (py/accel.py) apply to it.

usage: python3 via_twin.py check [STEPS]        direct run of this machine to STEPS (default 3*10^6); every sweep
                                                compared with one visit of the twin and with counters.step
       python3 via_twin.py far DIGITS SECONDS   the twin's exact accelerated rule from this machine's state at step
                                                3*10^6: run to 10^DIGITS sweeps or SECONDS
"""
import os, sys, time
TWIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---", "py")
sys.path.insert(0, TWIN)
from counters import step, tape, machine_next, Unknown, LAST   # noqa: E402

M = "1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---"


def table(m):
    T = {}
    for i, p in enumerate(m.split("_")):
        for r in (0, 1):
            t = p[3 * r:3 * r + 3]
            T[(i, r)] = None if t[2] == "-" else (int(t[0]), 1 if t[1] == "R" else -1, ord(t[2]) - 65)
    return T


def sweeps(steps):
    """(step, tape mirrored into the twin's orientation) at every sweep start: state D on the leftmost cell, a 0."""
    T = table(M); tp = {}; pos = st = n = 0; lo = 0; out = []
    while n < steps:
        t = T[(st, tp.get(pos, 0))]
        if t is None:
            out.append((n, "HALT")); break
        w, d, st = t; tp[pos] = w; pos += d; n += 1
        if pos < lo: lo = pos
        if st == 3 and pos == lo and tp.get(pos, 0) == 0:
            ks = [k for k, v in tp.items() if v]
            out.append((n, "".join(str(tp.get(k, 0)) for k in range(min(ks), max(ks) + 1))[::-1]))
    return out


def parse(s):
    """the counter list whose tape (counters.tape) is s (a visit tape, ending in the 0 left of the head); None if
    there is none"""
    cs, ss, i, c = [], [], 0, 0
    while i < len(s):
        if s.startswith("10", i):
            c += 1; i += 2
        else:
            cs.append(c); ss.append(s[i]); c = 0; i += 1
    cs.append(c)
    return (cs, ss) if tape(cs, ss) == s else None


def check(steps):
    sw = sweeps(steps)
    same = rule = parsed = 0
    for (n1, s1), (n2, s2) in zip(sw, sw[1:]):
        nx, _ = machine_next(s1 + "0")
        same += nx.rstrip("0") == s2
        p = parse(s1 + "0")
        if p:
            parsed += 1
            try:
                cs, ss, _, _ = step(*p)
                rule += tape(cs, ss) == s2 + "0"
            except Unknown:
                pass
    print("%d sweeps to step %d: twin visit gives the next sweep %d times; counter list parsed %d, counters.step "
          "right %d" % (len(sw) - 1, steps, same, parsed, rule))


def far(digits, secs):
    from accel import schedules, advance
    sw = sweeps(3_000_000)
    cs, ss = parse(sw[-1][1] + "0"); v = len(sw)
    print("start: sweep %d (step %d), %d counters" % (v, sw[-1][0], len(cs)))
    maxv = 10 ** digits; t0 = time.time(); n_ev = 0; slots = []; nxt = 10 ** len(str(v))
    try:
        while v < maxv and time.time() - t0 < secs:
            decs, over, sf = schedules(cs, ss)
            m = len(cs); T = over
            for k in range(m - 1):
                if cs[k] >= 1:
                    z = decs[k].kth(cs[k])
                    if z is not None and z < T: T = z
                zt = decs[k].kth(cs[k] + 1)
                if zt is not None and zt < T: T = zt
            cs = advance(cs, ss, T, decs)
            ss = [("0" if (sf[k + 1] is not None and sf[k + 1] < T) else s) for k, s in enumerate(ss)]
            v += T
            cs, ss, st, kind = step(cs, ss); v += 1; n_ev += 1
            if kind in ("slot", "merge"):
                slots.append((LAST.get("x"), LAST.get("j")))
            while v >= nxt:
                print("sweeps >= 10^%d: %d counters, %d events, %.0fs" % (len(str(nxt)) - 1, len(cs), n_ev,
                      time.time() - t0), flush=True)
                nxt *= 10
    except Unknown as u:
        print("OUTSIDE THE RULE at sweep ~2^%d" % v.bit_length(), u)
    print("sweeps ~10^%d, %d counters, %d events, %.0fs" % (len(str(v)) - 1, len(cs), n_ev, time.time() - t0))
    xs = [x for x, j in slots if j and j > 1 and x]
    if xs:
        print("slot rebuilds with a counter x left of the slot: %d, smallest x %d" % (len(xs), min(xs)))


if __name__ == "__main__":
    if sys.argv[1] == "check":
        check(int(float(sys.argv[2])) if len(sys.argv) > 2 else 3_000_000)
    else:
        far(int(sys.argv[2]), float(sys.argv[3]))

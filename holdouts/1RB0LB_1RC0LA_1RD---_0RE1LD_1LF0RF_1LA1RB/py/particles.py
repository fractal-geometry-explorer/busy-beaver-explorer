"""The particle model of 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB, and of its mirror image
1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF (the same table mirrored, started in another state).

The model works at the returns of the head to the left end (state A on the leftmost visited cell).  There the tape is
    0^inf  0 0 0 1 1 0 0  W^n0  D1  W^n1  D2 ... Dk  W^nk  E  0^inf,        W = 1^8 00,
a left end, background words, defects ("gliders") D1..Dk and a right-end word E.  The configuration is the list of
the nonstandard items (a run of 1s and the 0s after it, other than 1^8 00) with their positions.

One return of the head is computed glider by glider, each by an exact run of the machine on a short window:
  * going right, the head crosses the background and meets D1, D2, ...; a glider either lets the head through or turns
    it back.  Whether it does is a run of the window  left end, min(m,3) words, D, min(n,3) words, a blocker.
  * every glider the head reached changes.  The one that turned the head back: same window.  A glider the head
    passed: the window continues with everything up to the place where the head turned (gaps cut to 3 words), so the
    return sweep comes in as it really does.
  * the return sweep is "even" or "odd": odd when it comes back shifted by 3 cells (made by the right end when the
    head reaches it in state 1^12, or by a few rare merged gliders).  An odd return makes the left end emit a new
    glider; this is computed by the same window, run on through the three extra visits of the left end that follow.
Nothing else is assumed.  The model is exact if a glider's change does not depend on the background more than
3 words away and on gliders beyond the turning point; `check` and `far` test this against the machine.

usage (from the repository root; FOLDER = holdouts/1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB):
  python3 FOLDER/py/particles.py check [mirror] [STEPS]   every return of a direct run (default 1e9 steps):
                                                         the model predicts each one from the one before
  python3 FOLDER/py/particles.py far [mirror] [STEPS]     the model run freely from step ~1000 against the exact
                                                         macro simulator up to STEPS (default 1e14; ~1 min per 1e14)
  python3 FOLDER/py/particles.py rules [mirror] [STEPS]   the catalogue of glider visits seen in a direct run
  python3 FOLDER/py/particles.py long [mirror] RETURNS OUT.jsonl [EVERY]   free run: births, growth, snapshots
"""
import functools
import json
import os
import re
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.abspath(os.path.join(HERE, "..", "..", ".."))
M = "1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB"
MIRROR = "1RB0LB_1RC1LD_1LD0RD_1LE0RC_1LF---_0LA1RF"
W = "1" * 8 + "00"
PRE = "000" + "1100"              # the left end, from the leftmost visited cell (where state A stands)
BLOCK = "1" * 16 + "00" + W * 3    # a glider (shape 16.2) that always turns the head back

TT = {}
for _s, _blk in enumerate(M.split("_")):
    for _y in (0, 1):
        _t = _blk[3 * _y:3 * _y + 3]
        TT[(_s, _y)] = None if _t[2] == "-" else (int(_t[0]), 1 if _t[1] == "R" else -1, ord(_t[2]) - 65)


class Unknown(Exception):
    pass


def run_window(cells, pos, state, stop, maxsteps=10 ** 6):
    """Run the machine on the list `cells` (grown on the right as needed) until stop(...) returns a value."""
    c = list(cells)
    k = 0
    mx = pos
    while True:
        if pos < 0:
            raise Unknown("head left the window")
        if pos >= len(c):
            c.extend([0] * 64)
        t = TT[(state, c[pos])]
        if t is None:
            return c, pos, state, k, mx, "HALT"
        c[pos] = t[0]
        pos += t[1]
        state = t[2]
        k += 1
        mx = max(mx, pos)
        r = stop(c, pos, state, k)
        if r:
            return c, pos, state, k, mx, r
        if k > maxsteps:
            raise Unknown("local run too long")


def items_of(cells, base=0):
    return [(base + m.start(), len(m.group(1)), len(m.group(2))) for m in re.finditer(r"(1+)(0*)", cells)]


def nonstd(its):
    return [it for it in its if not (it[1] == 8 and it[2] == 2)]


def clusters_of(items, gap=10):
    """Items closer than `gap` cells (one background word) form one glider (a merged pair is one cluster)."""
    cl, cur = [], []
    for it in items:
        if cur and it[0] - (cur[-1][0] + cur[-1][1] + max(cur[-1][2], 0)) <= gap:
            cur.append(it)
            continue
        if cur:
            cl.append(cur)
        cur = [it]
    if cur:
        cl.append(cur)
    return cl


def render(cl):
    """Cell string of a cluster, background words filled in between its items."""
    s, e = "", cl[0][0]
    for p, o, z in cl:
        if (p - e) % 10:
            raise Unknown(f"items off the background lattice at {p}")
        s += W * ((p - e) // 10) + "1" * o + "0" * max(z, 0)
        e = p + o + max(z, 0)
    return s


def shape(cells):
    """1^16 00 -> '16.2'; items separated by spaces."""
    return " ".join(f"{len(a)}.{len(b)}" for a, b in re.findall(r"(1+)(0*)", cells))


@functools.lru_cache(maxsize=None)
def visit(m, D, n, tail, cut=True, rets=1):
    """Exact run of one return over the window: the left end, m background words, the glider D, n words, `tail`.
    From state A on the leftmost cell until state A is back on the leftmost visited cell (the `rets`-th time).
    Returns (passed, new items from D's old start on, relative to it, cut before the tail if `cut`;
    shift of the left end; rightmost 1 relative to D's start)."""
    pad = 20
    left = "0" * pad + PRE + W * m
    start = len(left)
    tape = [int(x) for x in left + D + W * n + tail]
    dend = start + len(D)
    blk = dend + 10 * n
    st = {"in": False, "mn": pad, "r": 0}

    def stop(c, p, s, k):
        if p >= start:
            st["in"] = True
        st["mn"] = min(st["mn"], p)
        if st["in"] and s == 0 and p == st["mn"]:
            st["r"] += 1
            if st["r"] == rets:
                return "RET"
        return None

    c, p, s, k, mx, r = run_window(tape, pad, 0, stop)
    if r == "HALT":
        raise Unknown(f"the machine halts in the local run of {shape(D)}")
    its = items_of("".join(map(str, c)))
    hi = max(i for i, x in enumerate(c) if x)
    lim = blk - 5 if cut else 10 ** 9
    new = tuple((q - start, o, z) for q, o, z in nonstd(its) if p + 7 <= q < lim)
    if not cut and new and new[-1][0] + start + new[-1][1] - 1 == hi:
        new = new[:-1] + ((new[-1][0], new[-1][1], -1),)
    return mx >= dend, new, p - pad, hi - start


def place(new, start, m, lo, dlo4):
    """Absolute positions of a local run's items.  After an odd return (dlo4 given) the items near the left end
    (the new glider) are placed from the new left end: the window had only min(m,3) words there."""
    out = []
    for q, o, z in new:
        if dlo4 is not None and q + 7 + 10 * m - dlo4 < 30:
            out.append((lo + dlo4 + q + 7 + 10 * m - dlo4, o, z))
        else:
            out.append((start + q, o, z))
    return out


def step(c, rules=None):
    """One return.  c = {'lo', 'hi', 'body'}: body = the nonstandard items right of the left end, the last one the
    right end (zeros = -1).  Returns the configuration at the next return (for an odd return: after the three
    extra visits of the left end that follow it), with 'odd' and 'src' (what made the return odd)."""
    lo, body = c["lo"], c["body"]
    odd0 = False
    cls = clusters_of(body)
    starts = [cl[0][0] for cl in cls]
    ends = [cl[-1][0] + cl[-1][1] + max(cl[-1][2], 0) for cl in cls]
    prev, info, turn = lo + 7, [], None
    for i, cl in enumerate(cls[:-1]):
        m, n = (starts[i] - prev) // 10, (starts[i + 1] - ends[i]) // 10
        D = render(cl)
        passed = visit(min(m, 3), D, min(n, 3), BLOCK)[0]
        info.append((min(m, 3), D, min(n, 3)))
        prev = ends[i]
        if not passed:
            turn = i
            break
    newbody = []
    dlo4 = None
    if turn is None:                      # the head reaches the right end
        recl = cls[-1]
        m = min((recl[0][0] - prev) // 10, 3)
        RE = render(recl[:-1] + [(recl[-1][0], recl[-1][1], 0)])
        _, new, dlo, _ = visit(m, RE, 0, "", False)
        odd = dlo == -1
        if odd and len(cls) == 1:
            _, new, dlo4, _ = visit(m, RE, 0, "", False, 4)
            odd0 = True
        endnew = place(new, recl[0][0], m, lo, dlo4)
        src = "end " + shape(RE)
        if rules is not None:
            key = ("end", shape(RE), dlo, tuple(new))
            rules[key] = rules.get(key, 0) + 1
    else:
        m, D, n = info[turn]
        _, new, dlo, _ = visit(m, D, n, BLOCK)
        odd = dlo == -1
        if odd and turn == 0:
            _, new, dlo4, _ = visit(m, D, n, BLOCK, True, 4)
            odd0 = True
        endnew = place(new, starts[turn], m, lo, dlo4)
        src = "turn " + shape(D)
        if rules is not None:
            key = ("turn", shape(D), dlo, tuple(new))
            rules[key] = rules.get(key, 0) + 1
        info = info[:turn]
    gaps = [(starts[k + 1] - ends[k]) // 10 for k in range(len(cls) - 1)]
    last = len(cls) - 1 if turn is None else turn
    for i, (m, D, n) in enumerate(info):          # the gliders the head passed, in the real return sweep
        t = ""
        for k in range(i + 1, last + 1):
            Dk = RE if (turn is None and k == len(cls) - 1) else render(cls[k])
            t += (W * min(gaps[k - 1], 3) if k > i + 1 else "") + Dk
        if turn is not None:
            t += W * 3
        _, new, dlo, _ = visit(m, D, n, t)
        if rules is not None:
            key = ("pass", shape(D), dlo, tuple(new))
            rules[key] = rules.get(key, 0) + 1
        d4 = None
        if i == 0:
            odd = dlo == -1
            if odd:
                _, new, d4, _ = visit(m, D, n, t, True, 4)
                odd0, dlo4 = True, d4
        newbody += place(new, starts[i], m, lo, d4)
    newbody += endnew
    if turn is not None:
        newbody += [it for cl in cls[turn + 1:] for it in cl]
    hi = max(c["hi"], newbody[-1][0] + newbody[-1][1] - 1)
    if odd:
        if not odd0:
            raise Unknown("odd return without the left-end run")
        return dict(lo=lo + dlo4, hi=hi, body=newbody, odd=True, src=src)
    return dict(lo=lo - 2, hi=hi, body=newbody, odd=False, src=None)


# ------------------------------------------------------------------ comparison with the machine

def parse_return(line):
    a, b = line.split(";")
    k, lo, hi, mh = map(int, a.split())
    its = []
    for x in b.split():
        p, r = x.split(":")
        o, z = r.split(".")
        its.append((int(p), int(o), int(z)))
    return dict(k=k, lo=lo, hi=hi, body=its[1:], ok=its[0] == (lo + 3, 2, 2) and its[-1][2] == -1)


def returns_lines(mirror, steps):
    exe = os.path.join(tempfile.gettempdir(), "g01_returns")
    src = os.path.join(HERE, "..", "c", "returns.c")
    if not os.path.exists(exe) or os.path.getmtime(exe) < os.path.getmtime(src):
        subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    args = [exe, MIRROR, str(steps), "C", "R"] if mirror else [exe, M, str(steps), "A", "L"]
    out = subprocess.run(args, capture_output=True, text=True, check=True).stdout
    return [l for l in out.splitlines() if l and not l.startswith(("END", "HALT"))]


FIRST = 10   # from the 11th return on, the model applies (before it the tape is too short)


def check(mirror, steps):
    lines = returns_lines(mirror, steps)
    i, c, n, odd, rules = FIRST, parse_return(lines[FIRST]), 0, 0, {}
    while True:
        c2 = step(c, rules)
        di = 4 if c2["odd"] else 1
        if i + di >= len(lines):
            break
        r = parse_return(lines[i + di])
        if not r["ok"] or (r["lo"], r["body"]) != (c2["lo"], c2["body"]):
            print(f"MISMATCH at return line {i + di}, step {r['k']}")
            print(" model", c2["lo"], c2["body"])
            print(" run  ", r["lo"], r["body"])
            return False, rules
        n += 1
        odd += c2["odd"]
        i += di
        c = r
    print(f"{'mirror ' if mirror else ''}{n} returns from step {parse_return(lines[FIRST])['k']} to step "
          f"{parse_return(lines[i])['k']}: each predicted exactly from the one before ({odd} odd returns, "
          f"{len(rules)} distinct local rules)")
    return True, rules


def msim_items(line, mirror):
    """Items of a configuration printed by msim (blocks^count), the long runs of blocks shortened (positions kept)."""
    f = line.split()
    toks = [t for t in f[2:] if t != "|"]
    if mirror:
        toks = [t.split("^")[0][::-1] + ("^" + t.split("^")[1] if "^" in t else "") for t in toks[::-1]]
    red, cuts = [], []
    for t in toks:
        b, n = (t.split("^")[0], int(t.split("^")[1])) if "^" in t else (t, 1)
        if n > 6:
            red.append(b * 3)
            cuts.append((len("".join(red)), (n - 6) * len(b)))
            red.append(b * 3)
        else:
            red.append(b * n)
    s = "".join(red)
    its = []
    for m in re.finditer(r"(1+)(0*)", s):
        q = m.start()
        its.append((q + sum(L for c, L in cuts if c <= q), len(m.group(1)), len(m.group(2))))
    return int(f[0]), its


def far(mirror, steps):
    lines = returns_lines(mirror, 10 ** 6)
    c = parse_return(lines[FIRST])
    exe = os.path.join(tempfile.gettempdir(), "g01_msim")
    src = os.path.join(REPO, "holdouts", "1RB0LB_1RC0LA_1LB0RD_1RE1RD_1RB1RF_1LA---", "c", "msim.c")
    subprocess.run(["gcc", "-O2", "-o", exe, src], check=True)
    p = subprocess.Popen([exe, MIRROR if mirror else M, "10", str(steps), "-", "2000", "r" if mirror else "l"],
                         stdout=subprocess.PIPE, text=True)
    ret = matched = 0
    sig = lambda its, left, rp: tuple((q - rp, o, z) for q, o, z in its if q >= left + 60 and not (o == 8 and z == 2))
    for line in p.stdout:
        if line.startswith(("END", "HALT")):
            if line.startswith("HALT"):
                print("the macro simulator halted:", line[:100])
            continue
        k, its = msim_items(line, mirror)
        first, rp = its[0][0], its[-1][0]
        its = its[:-1] + [(rp, its[-1][1], -1)]
        want, width = sig(its, first, rp), rp - first
        while True:
            b = c["body"]
            if sig(b, c["lo"], b[-1][0]) == want:
                matched += 1
                break
            if b[-1][0] - c["lo"] > width + 40:
                print(f"NO MATCH with the macro simulator at step {k} (model return {ret})")
                return False
            c = step(c)
            ret += 1
    print(f"{'mirror ' if mirror else ''}model run freely for {ret} returns: equal to the macro simulator at all "
          f"{matched} checkpoints, the last at step {k}")
    return True


def rules_table(rules):
    rows = sorted(rules.items(), key=lambda x: -x[1])
    for (kind, sh, dlo, new), cnt in rows:
        if not new:
            out = "(nothing: the glider is gone)"
        else:
            out, e = [], None
            for q, o, z in new:
                if e is not None and q > e:
                    out.append(f"[{(q - e) // 10}]")
                out.append(f"{o}.{z}")
                e = q + o + max(z, 0)
            out = f"{new[0][0]:+d}: " + " ".join(out)
        print(f"{cnt:8d}  {kind:5s} {sh:28s} {'odd ' if dlo == -1 else '    '} -> {out}")


def long_run(mirror, R, out, every):
    lines = returns_lines(mirror, 10 ** 6)
    c = parse_return(lines[FIRST])
    t0 = time.time()
    with open(out, "w") as f:
        for r in range(1, R + 1):
            c2 = step(c)
            if c2["odd"]:
                f.write(json.dumps(dict(ev="birth", ret=r, lo=c2["lo"], hi=c2["hi"], src=c2["src"])) + "\n")
            if c2["hi"] > c["hi"]:
                f.write(json.dumps(dict(ev="grow", ret=r, hi=c2["hi"])) + "\n")
            c = c2
            if r % every == 0:
                cls = clusters_of(c["body"])
                f.write(json.dumps(dict(ev="snap", ret=r, lo=c["lo"], hi=c["hi"],
                                        cl=[(cl[0][0], shape(render(cl))) for cl in cls[:-1]])) + "\n")
                f.flush()
        f.write(json.dumps(dict(ev="end", ret=R, sec=round(time.time() - t0))) + "\n")


if __name__ == "__main__":
    a = sys.argv[1:]
    if not a:
        print(__doc__)
        sys.exit(2)
    cmd = a.pop(0)
    mir = bool(a) and a[0] == "mirror"
    if mir:
        a.pop(0)
    if cmd == "check":
        ok, _ = check(mir, int(float(a[0])) if a else 10 ** 9)
        sys.exit(0 if ok else 1)
    if cmd == "far":
        sys.exit(0 if far(mir, a[0] if a else "1e14") else 1)
    if cmd == "rules":
        ok, rules = check(mir, int(float(a[0])) if a else 10 ** 9)
        rules_table(rules)
    if cmd == "long":
        long_run(mir, int(float(a[0])), a[1], int(a[2]) if len(a) > 2 else 20000)

"""From sampled tapes to halting shapes, and how close each machine's own run comes to them.

usage: python3 tools/outside/halt_shapes/shapes.py SRC WORK [STEPS]     (default 300,000,000; about 3 minutes, 4 cores)

Reads WORK/decoded.json (written by extract.py) and writes shapes.json here. A shape is a state, the cell under the head
and a finite word on each side; every tape that contains it halts. For each machine:
1. every sampled tape is run on the machine, and only the cells the run touches are kept: that is a shape, whatever the
   rest of the tape holds. Shapes that contain a shorter one are dropped.
2. scan.cpp follows the run from blank tape and counts, for the 30 shortest shapes, the least number of wrong cells.
3. a backward search from the undefined transition asks whether every way to halt passes one of the shapes ("complete":
   the machine halts exactly when it reaches one of them). "open" means not shown: the search is cut at 60 steps or
   4,000 configurations, and a statement about a family gives only the members that were sampled.
"""
import collections
import itertools
import json
import os
import re
import subprocess
import sys
import tempfile
from multiprocessing import Pool
from multiprocessing.pool import ThreadPool

HERE = os.path.dirname(os.path.abspath(__file__))
REPO = os.path.dirname(os.path.dirname(os.path.dirname(HERE)))
KEEP, SIDE = 30, 60
SAMPLES, CAP = 200, 3_000_000
SRC = sys.argv[1] if len(sys.argv) > 1 else ""


def table(m):
    """TNF -> table[state][symbol] = None or (write, direction, next state)"""
    return [[None if r[i:i + 3] == "---" else (int(r[i]), 1 if r[i + 1] == "R" else -1, ord(r[i + 2]) - 65)
             for i in (0, 3)] for r in m.split("_")]


def run(T, tape, cap):
    """run one sample to its halt -> (state, left, head, right, steps) cut down to the cells touched, or None"""
    q, rest = tape.split(" ", 1)
    if q == "H":
        return None
    left, head, right = rest.split("|")
    t = {0: int(head)}
    t.update({-1 - i: int(c) for i, c in enumerate(left)})
    t.update({1 + i: int(c) for i, c in enumerate(right)})
    start, q0 = dict(t), int(q)
    q, p, lo, hi = q0, 0, 0, 0
    for n in range(cap):
        a = T[q][t.get(p, 0)]
        if a is None:
            return (q0, "".join(str(start.get(-1 - i, 0)) for i in range(-lo)), start[0],
                    "".join(str(start.get(1 + i, 0)) for i in range(hi)), n)
        t[p] = a[0]
        p += a[1]
        q = a[2]
        lo, hi = min(lo, p), max(hi, p)
    return None


def their_table(m, name, files):
    """some statements are about another table defined in the same file, a renamed or mirrored copy of the machine"""
    for f in files[m]:
        with open(os.path.join(SRC, f["dir"], f["path"])) as g:
            k = re.search(r"def " + re.escape(name) + r"\s*:\s*Machine[^|]*((?:\s*\|[^\n]*)+)", g.read())
        if not k:
            continue
        T = [[None, None] for _ in range(6)]
        for a, b, r in re.findall(r"\|\s*(\d)\s*,\s*(\d)\s*=>\s*([^\n]*)", k.group(1)):
            z = re.search(r"some (\d)\D+?(\d)\D*?(left|right)", r)
            if z:
                T[int(a)][int(b)] = (int(z.group(2)), 1 if z.group(3) == "right" else -1, int(z.group(1)))
        return T
    return None


def renaming(T, U):
    """(sigma, mirror) with state q of T being sigma[q] of U, or None"""
    for s in itertools.permutations(range(6)):
        for d in (1, -1):
            if all((T[q][a] is None) == (U[s[q]][a] is None) and
                   (T[q][a] is None or (T[q][a][0], d * T[q][a][1], s[T[q][a][2]]) == U[s[q]][a])
                   for q in range(6) for a in (0, 1)):
                return s, d
    return None


def rename_back(tape, s, d):
    q, rest = tape.split(" ", 1)
    left, head, right = rest.split("|")
    if d < 0:
        left, right = right, left
    return f"{s.index(int(q))} {left}|{head}|{right}"


def contains(long, short):
    return long[0] == short[0] and long[2] == short[2] and long[1].startswith(short[1]) and long[3].startswith(short[3])


def shapes_of(job):
    m, statements, files = job
    T, out = table(m), {}
    for name, s in statements.items():
        tapes = (s.get("samples") or [])[:SAMPLES]
        o = out[name] = {}
        if not tapes:
            o["error"] = s.get("err") or "no tape satisfied the hypotheses"
            continue
        k = re.search(r"\[(\w+)\]\s*⊢|(?:Star|Plus|multiStep|ReachesIn) (\w+)", s["text"])
        tm = k and (k.group(1) or k.group(2))
        if tm and tm not in ("target_tm", "target", "tm", "M"):
            U = their_table(m, tm, files)
            if U and U != T:
                r = renaming(T, U)
                if r is None:
                    o["error"] = "about another machine"
                    continue
                tapes = [rename_back(z, *r) for z in tapes]
        if s.get("dropped_hyps"):
            o["dropped"] = s["dropped_hyps"]
        got, halted = {}, 0
        cap = 20000 if s.get("dropped_hyps") else CAP
        for z in tapes:
            c = run(T, z, cap)
            if c:
                got[c[:4]] = c[4]
                halted += 1
        o["tapes"], o["halt"] = len(tapes), halted
        least = []
        for k in sorted(got, key=lambda k: (len(k[1]) + len(k[3]), k)):
            if not any(contains(k, j) for j in least):
                least.append(k)
        o["shapes"] = [list(k) + [got[k]] for k in least]
    return m, out


def near(job):
    """scan.cpp for one machine -> list of dicts, one per kept shape"""
    m, statements, steps, exe = job
    who = {}
    for n, s in statements.items():
        for k in s.get("shapes", []):
            who.setdefault(tuple(k[:4]), [k[4], []])[1].append(n)
    ks = [k for k in sorted(who, key=lambda k: (len(k[1]) + len(k[3]), k))[:KEEP] if max(len(k[1]), len(k[3])) <= SIDE]
    if not ks:
        return m, len(who), None, []
    r = subprocess.run([exe, m, str(steps)], capture_output=True, text=True, check=True,
                       input="\n".join(f"{q} {a or '.'} {h} {b or '.'}" for q, a, h, b in ks)).stdout.split("\n")
    res = []
    for k, line in zip(ks, [z for z in r if "vis=" in z]):
        d = dict(x.split("=") for x in line.split()[4:])
        res.append({"shape": list(k), "steps_to_halt": who[k][0], "from": who[k][1], "visits": int(d["vis"]),
                    "wrong": int(d["best"]), "times": int(d["nbest"]), "last": int(d["last"]),
                    "one_wrong_late": int(d["late"]), "culprits": [int(x) for x in d["cul"].split(",") if x]})
    return m, len(who), r[0], res


def backward(job):
    """does every way to halt pass one of the shapes?"""
    m, shapes, maxd, maxn = job
    T = table(m)
    pre = {q: [] for q in range(6)}
    level = []
    for p in range(6):
        for b in (0, 1):
            if T[p][b] is None:
                level.append((p, 0, {0: b}))
            else:
                w, d, q = T[p][b]
                pre[q].append((p, b, w, d))
    pats = [(q, h, [(-1 - i, int(c)) for i, c in enumerate(a)] + [(1 + i, int(c)) for i, c in enumerate(b)])
            for q, a, h, b in shapes]

    def hit(q, pos, t):
        return any(q == a and t.get(pos) == h and all(t.get(pos + o) == v for o, v in cs) for a, h, cs in pats)

    level = [x for x in level if not hit(*x)]
    depth = 0
    while level and depth < maxd and len(level) <= maxn:
        nxt = []
        for q, pos, t in level:
            for p, b, w, d in pre[q]:
                x = pos - d
                if t.get(x, w) == w:
                    u = dict(t)
                    u[x] = b
                    if not hit(p, x, u):
                        nxt.append((p, x, u))
        level = nxt
        depth += 1
    return m, not level


def main():
    work, steps = sys.argv[2], int(sys.argv[3]) if len(sys.argv) > 3 else 300_000_000
    with open(os.path.join(work, "decoded.json")) as f:
        dec = json.load(f)
    with open(os.path.join(HERE, "..", "sources.json")) as f:
        files = json.load(f)["deepmind"]
    with Pool(4) as p:
        st = dict(p.imap_unordered(shapes_of, [(m, s, files) for m, s in dec.items()], chunksize=2))
        every = [(m, sorted({tuple(k[:4]) for s in x.values() for k in s.get("shapes", [])}), 60, 4000) for m, x in st.items()]
        complete = dict(p.imap_unordered(backward, [e for e in every if e[1]], chunksize=4))
    with tempfile.TemporaryDirectory() as tmp:
        exe = os.path.join(tmp, "scan")
        subprocess.run(["g++", "-O3", "-march=native", "-o", exe, os.path.join(HERE, "scan.cpp")], check=True)
        with ThreadPool(4) as p:
            scans = {m: (n, r, x) for m, n, r, x in p.imap_unordered(near, [(m, s, steps, exe) for m, s in st.items()])}
    out = {}
    for m in sorted(st):
        n, first, x = scans[m]
        for s in st[m].values():
            if "shapes" in s:
                s["shapes"] = len(s["shapes"])
        out[m] = {"statements": st[m], "distinct_shapes": n, "complete": complete.get(m), "shapes": x}
        if first and first != f"steps {steps}":
            out[m]["run"] = first
    with open(os.path.join(HERE, "shapes.json"), "w") as f:
        f.write('{\n "steps": %d,\n "machines": {\n' % steps)
        f.write(",\n".join(f"  {json.dumps(m)}: {json.dumps(x, ensure_ascii=False)}" for m, x in out.items()))
        f.write("\n }\n}\n")
    ss = [s for x in out.values() for s in x["statements"].values()]
    bad = [(m, n) for m, x in out.items() for n, s in x["statements"].items()
           if "tapes" in s and s["halt"] < s["tapes"] and "dropped" not in s]
    print(len(out), "machines,", len(ss), "statements,", sum("tapes" in s for s in ss), "with tapes")
    print("statements with every tape halting:", sum("tapes" in s and s["halt"] == s["tapes"] for s in ss))
    print("a tape that does not halt although no hypothesis was dropped:", bad)
    print("complete:", collections.Counter(x["complete"] for x in out.values()))
    print("runs that halted or stopped early:", [(m, x["run"]) for m, x in out.items() if "run" in x])
    print("shapes reached:", [(m, s["shape"]) for m, x in out.items() for s in x["shapes"] if s["wrong"] == 0])


if __name__ == "__main__":
    main()

"""bgwords.py: background words of every undecided machine's tape, and groups of machines that share them.

usage: python3 holdouts/least-touched-audit/bgwords.py [STEPS]     (default 100000000; from the repository root;
                                                                   needs gcc)

For each undecided machine the plain simulator tools/c/tmrun.c runs STEPS steps from blank tape.  The visited tape
at the end is cut greedily into stretches w^k (a word w of at most 12 cells repeated, at least 4 periods long; at
each position the longest stretch wins).  The share of the tape covered by each word is recorded, with words taken
up to rotation and mirror image and reduced to their primitive root.  A machine's signature is the set of words that
cover at least 10% of its tape, without the words 0, 1 and 01, which say nothing.

This is a measurement on one tape, not a proof, and a coarse one: two machines with the same signature need not
work the same way.  It is meant to propose candidates.  Writes bgwords.json next to this file:
  machines   {machine: {family, cells, cover: {word: share}, signature: [words]}}
  join       signatures shared by machines without a family and members of ranked families
  new        signatures shared by two or more machines without a family from different table sets
"""
import collections
import json
import os
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
HOLD = os.path.dirname(HERE)
REPO = os.path.dirname(HOLD)
TRIVIAL = {"0", "1", "01"}


def expand(tokens):
    s = []
    for t in tokens:
        if ">" in t:
            t = t.split(">")[1]
        if "<" in t:
            t = t.split("<")[0]
        if not t:
            continue
        if "^" in t:
            a, b = t.split("^")
            s.append(a * int(b))
        else:
            s.append(t)
    return "".join(s)


def canon(w):
    n = len(w)
    for d in range(1, n + 1):
        if n % d == 0 and w[:d] * (n // d) == w:
            w = w[:d]
            break
    return min(u[i:] + u[:i] for u in (w, w[::-1]) for i in range(len(u)))


def cover(t, maxp=12, minrep=4):
    n = len(t)
    ext = {}
    for p in range(1, maxp + 1):
        e = [0] * (n + 1)
        for j in range(n - p - 1, -1, -1):
            e[j] = e[j + 1] + 1 if t[j] == t[j + p] else 0
        ext[p] = e
    cov = collections.Counter()
    i = 0
    while i < n:
        best = (0, 0)
        for p in range(1, maxp + 1):
            length = ext[p][i] + p
            if length >= minrep * p and length > best[0]:
                best = (length, p)
        if best[0]:
            cov[canon(t[i:i + best[1]])] += best[0]
            i += best[0]
        else:
            i += 1
    return cov, n


def measure(tmrun, machine, steps):
    out = subprocess.run([tmrun, machine, str(steps), "every", str(steps)], capture_output=True, text=True).stdout
    for line in out.splitlines():
        p = line.split()
        if p and p[0].isdigit():
            t = expand(p[1:]).strip("0")
            if len(t) > 400000:                       # very long tapes: both ends
                t = t[:200000] + t[-200000:]
            cov, n = cover(t)
            return n, {k: round(v / n, 3) for k, v in cov.most_common(6) if n and v / n >= 0.02}
    return 0, {}


if __name__ == "__main__":
    steps = int(float(sys.argv[1])) if len(sys.argv) > 1 else 100000000
    tmrun = os.path.join(tempfile.mkdtemp(), "tmrun")
    subprocess.run(["gcc", "-O2", "-o", tmrun, os.path.join(REPO, "tools", "c", "tmrun.c"), "-I",
                    os.path.join(REPO, "tools", "c")], check=True)
    fams = json.load(open(os.path.join(HOLD, "families.json")))
    fam = fams["machine"]
    tset = {x["m"]: x.get("set") for g in fams["families"] + fams["residual"] if isinstance(g["machines"], list)
            for x in g["machines"]}
    machines = {}
    groups = collections.defaultdict(list)
    for m in fam:
        cells, cov = measure(tmrun, m, steps)
        sig = sorted(w for w, v in cov.items() if v >= 0.10 and w not in TRIVIAL)
        machines[m] = dict(family=fam[m], cells=cells, cover=cov, signature=sig)
        if sig:
            groups[tuple(sig)].append(m)
    join, new = [], []
    for sig, ms in sorted(groups.items(), key=lambda kv: (-len(kv[1]), kv[0])):
        free = [m for m in ms if fam[m].startswith("F")]
        ranked = collections.Counter(fam[m] for m in ms if fam[m].startswith("R"))
        if free and ranked:
            join.append(dict(signature=list(sig), no_family=free, families=dict(ranked),
                             members=[m for m in ms if fam[m].startswith("R")]))
        elif len(free) >= 2 and len({tset.get(m, m) for m in free}) >= 2:
            new.append(dict(signature=list(sig), no_family=free, table_sets=[tset.get(m) for m in free]))
    with open(os.path.join(HERE, "bgwords.json"), "w") as f:
        json.dump(dict(steps=steps, machines=machines, join=join, new=new), f, indent=1)
        f.write("\n")
    print(len(machines), "machines;", len(join), "signatures shared with ranked families;", len(new), "new groups")

"""The 40-machine nested block counter (F05): Lean `go`/`goT`/`clean` (lean/Family.lean) against the port cf.py
that the exact block-list runs (hybrid.py, f05_run.py) use for every clean visit.

For each test list l: Lean `decide (clean n l)`, `go n l`, `goT n l` with fuel n = len(l) against cf.clean(l),
cf.go(l), cf.steps(l).  Lists: every list of length 1..3 in a small box, then random near-clean lists to length 5.
Every machine folder whose Family.lean defines the same go/goT/clean (text identical up to the namespace) is
covered by the first one's run; folders whose text differs are evaluated on their own.
"""
import sys, os, re, random, glob, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, lean_list, ROOT

FIRST = "1RB0LC_0RC0RB_1LD0RE_0LE0LF_1LA0LB_0RA---"
sys.path.insert(0, os.path.join(ROOT, "holdouts", FIRST, "py"))
import cf  # noqa: E402


def inputs():
    L = []
    for k in (1, 2, 3):
        box = [range(0, 14), range(0, 26, 1), range(0, 8)][:k]
        for l in itertools.product(*box):
            L.append(list(l))
    rnd = random.Random(47)
    cap = [40, 200, 900, 4000, 20000]
    for _ in range(3000):
        k = rnd.randint(2, 5)
        l = [rnd.randrange(0, cap[i]) for i in range(k)]
        if rnd.random() < 0.8:
            l[0] |= 1
            for i in range(1, k):
                l[i] &= ~1
            for i in range(1, k - 1):
                if rnd.random() < 0.9:
                    l[i] = max(l[i], 2 + 18 * 5 ** (i - 1) + 2 * rnd.randrange(0, 50))
            l[0] = max(l[0], 7 + 2 * rnd.randrange(0, 3)) if rnd.random() < 0.9 else l[0]
        L.append(l)
    return L


def defs_text(path):
    s = open(path).read()
    out = []
    for name in ("bump", "go", "goT", "clean", "tailEff", "cfl"):
        m = re.search(r"^def %s\b.*?(?=^\S)" % name, s, re.S | re.M)
        out.append(m.group(0) if m else None)
    return out


def run(folder):
    d = os.path.join(ROOT, "holdouts", folder, "lean")
    ns = re.search(r"^namespace (\w+)", open(os.path.join(d, "Family.lean")).read(), re.M).group(1)
    L = inputs()
    body = f"""open {ns}.FA
#eval do
  for l in (← readInputs INPUTS) do
    let n := l.length
    if decide (clean n l) then
      IO.println s!"1 {{go n l}} {{goT n l}}"
    else
      IO.println "0"
"""
    lines = lean_lines(d, ["Family"], body, inputs=L)
    assert len(lines) == len(L), (len(lines), len(L))
    nclean = bad = 0
    for l, line in zip(L, lines):
        c = cf.clean(l)
        if line == "0":
            ok = not c
        else:
            nclean += 1
            ok = c and line == f"1 {cf.go(l)} {cf.steps(l)}".replace("[", "[").replace(" ,", ",")
            if c and not ok:
                ok = line == "1 " + str(cf.go(l)).replace(" ", "").replace(",", ", ") + " " + str(cf.steps(l))
        if not ok:
            bad += 1
            if bad < 10:
                print("MISMATCH", folder, l, "lean:", line, "port:", c, c and cf.go(l), c and cf.steps(l))
    return len(L), nclean, bad


if __name__ == "__main__":
    folders = sorted(os.path.basename(os.path.dirname(os.path.dirname(p)))
                     for p in glob.glob(os.path.join(ROOT, "holdouts", "*", "lean", "Family.lean"))
                     if "def goT" in open(p).read() and "def go :" in open(p).read())
    ref = defs_text(os.path.join(ROOT, "holdouts", FIRST, "lean", "Family.lean"))
    same, other = [], []
    for f in folders:
        (same if defs_text(os.path.join(ROOT, "holdouts", f, "lean", "Family.lean")) == ref else other).append(f)
    print(len(folders), "folders define go/goT/clean;", len(same), "with text identical to", FIRST)
    for f in [FIRST] + other + sys.argv[1:]:
        n, nc, bad = run(f)
        print(f, ":", n, "lists,", nc, "clean,", bad, "mismatches")

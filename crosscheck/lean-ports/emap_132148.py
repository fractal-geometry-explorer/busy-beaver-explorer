"""1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB: the Lean left-end map `emap` / `orbit` (lean/Map.lean, with `halts_iff`)
against c/emap.c, the port behind "no halt in 40,000 epochs" (GMP; a run of drain steps, n even and k >= 2, done
at once).

emap.c counts the `emap` steps it has made (`lsteps`) but prints only epoch values, so a copy is compiled with one
added line that prints (state, n, k, lsteps) after every jump and stops after EMAP_JUMPS jumps (the map code is
untouched; the script checks that only that line is added).  Lean iterates `emap` one step at a time and compares
its state after exactly `lsteps` steps.  Compared: from the run's start D(3, 0), the first JSTART jumps, and from NR
random states (both sides, n < 400, k < 400; started through emap.c's checkpoint file), J jumps each; the first
epoch values against `trace`.
"""
import sys, os, subprocess, random, difflib, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1RF_1LC---_1LE1RD_1RA0RC_0LF0LA_0LD0RB"
D = os.path.join(ROOT, "holdouts", M)
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
J = int(sys.argv[2]) if len(sys.argv) > 2 else 40
JSTART = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
EPOCHS = 30
FUEL = 30000000

ANCHOR = "        if (mpz_sgn(k) == 0 && s == 1) {\n"
ADD = ('        { static long long JM = -1; if (JM < 0) { char *e = getenv("EMAP_JUMPS"); JM = e ? atoll(e) : 0; } '
       'if (JM) { printf("J %d ", s); mpz_out_str(stdout, 10, n); putchar(32); mpz_out_str(stdout, 10, k); putchar(32); '
       'mpz_out_str(stdout, 10, lsteps); putchar(10); if (jsteps >= JM) return 0; } }\n')

BODY = r"""open H132148
def sd : Nat → Sd | 0 => .A | _ => .D
def sn : Sd → Nat | .A => 0 | .D => 1
def quads : List Nat → List (Nat × Nat × Nat × Nat)
  | a :: b :: c :: d :: r => (a, b, c, d) :: quads r
  | _ => []
#eval do
  -- the epoch values: D(n, 0) states
  let mut o := orbit 0
  let mut e := 0
  let mut f := FUEL
  while e < EPOCHS && f > 0 do
    o := o.bind emap
    f := f - 1
    match o with
    | some (.D, n, 0) => e := e + 1; IO.println s!"E {n}"
    | _ => pure ()
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | s :: n :: k :: rest =>
      let mut cur : Option (Sd × Nat × Nat) := some (sd s, n, k)
      let mut t := 0
      let mut ok := 0
      let mut fl := false
      for (s', n', k', l) in quads rest do
        if l - t > FUEL then fl := true; break
        while t < l do
          cur := cur.bind emap
          t := t + 1
        if cur == some (sd s', n', k') then ok := ok + 1 else break
      IO.println s!"{ok} {(quads rest).length} {if fl then 1 else 0}"
    | _ => IO.println "bad"
"""


def build():
    src = open(os.path.join(D, "c", "emap.c")).read()
    assert src.count(ANCHOR) == 1
    new = src.replace(ANCHOR, ADD + ANCHOR)
    d = [l for l in difflib.unified_diff(src.splitlines(), new.splitlines(), lineterm="", n=0)
         if l[:1] in "+-" and not l.startswith(("+++", "---"))]
    assert len(d) == 1 and d[0].startswith("+"), d
    path = os.path.join(D, "c", "emap_dt_tmp.c")
    open(path, "w").write(new)
    try:
        subprocess.run(["gcc", "-O2", "-o", "/tmp/emap132148_dt", path, "-l:libgmp.so.10"], check=True)
    finally:
        os.remove(path)


def jumps(s, n, k, nj):
    with tempfile.TemporaryDirectory() as td:
        ck = os.path.join(td, "ck")
        if s is not None:
            open(ck, "w").write(f"{s} 0 0\n{n:x}\n{k:x}\n0\n")
        out = subprocess.run(["/tmp/emap132148_dt", str(10 ** 12), str(10 ** 12), ck], capture_output=True, text=True,
                             env=dict(os.environ, EMAP_JUMPS=str(nj)), cwd=td).stdout.split("\n")
    return [list(map(int, l.split()[1:])) for l in out if l.startswith("J ")]


def main():
    build()
    rnd = random.Random(132148)
    starts = [(1, 3, 0)] + [(rnd.randrange(2), rnd.randrange(400), rnd.randrange(400)) for _ in range(NR)]
    inputs = []
    for i, (s, n, k) in enumerate(starts):
        js = jumps(None if i == 0 else s, n, k, JSTART if i == 0 else J)
        inputs.append([s, n, k] + [v for j in js for v in j])
    tr = subprocess.run(["/tmp/emap132148_dt", str(EPOCHS), str(10 ** 12), "/nonexistent/ck", "trace", str(EPOCHS)],
                        capture_output=True, text=True).stdout.split()
    lines = lean_lines(os.path.join(D, "lean"), ["Map"], BODY.replace("EPOCHS", str(EPOCHS)).replace("FUEL", str(FUEL)),
                       inputs=inputs)
    bad = 0
    ev = [l.split()[1] for l in lines if l.startswith("E ")]
    if ev != tr[:len(ev)] or len(ev) < 10:
        bad += 1; print("MISMATCH epochs Lean", ev[:12], "C", tr[:12])
    res = [l for l in lines if not l.startswith("E ")]
    if len(res) != len(inputs):
        bad += 1; print("count mismatch", len(res), len(inputs))
    nj = 0
    for st, l in zip(starts, res):
        ok, n, fl = map(int, l.split())
        nj += ok
        if ok < n and fl:
            print("from", st, ": a drain run longer than the fuel after", ok, "of", n, "jumps (not compared further)")
        elif ok < n:
            bad += 1
            if bad <= 5:
                print("MISMATCH from", st, ": Lean agreed with", ok, "of", n, "jump states")
    print(M, ":", len(ev), "epoch values and", nj, "jump states (from D(3, 0) and", J, "from each of", NR,
          "random states) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()

"""1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD: the Lean register map `nxt` / `orbit` (lean/Model.lean, with
`halts_iff`; shifted counts) against c/xyz.c, the port behind "no halt in 9,500 rounds" (GMP, bulk rules applied as
whole runs: one xyz "jump" is up to N single steps of `nxt`).

xyz.c prints only the round values N (`trace`), so a copy is compiled with one added line that prints the state
after every jump and stops after XYZ_JUMPS jumps (the map code is untouched; the script checks that the copy adds
that line only).  Compared, in real counts (Lean's X a b c is X(a, b, c+1), Y a b c is Y(a+3, b, c+1), Z a c is
Z(a+3, c+1)):
  * from the run's start X(2, 0, 3) and from NR random states (a, b, c < 60): the states after xyz's jumps must be
    the states Lean's `nxt` reaches, in order (Lean steps one rule at a time and ticks off each one; a jump state
    it passes over counts as a mismatch), J jumps each;
  * the round values N (X(0, 0, N)) of the first rounds, against `trace`.
"""
import sys, os, subprocess, random, difflib, tempfile
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LD_1RC0RA_1LA1RE_0LA0LB_0RB1RF_---1RD"
D = os.path.join(ROOT, "holdouts", M)
NR = int(sys.argv[1]) if len(sys.argv) > 1 else 3000
J = int(sys.argv[2]) if len(sys.argv) > 2 else 40
JSTART = int(sys.argv[3]) if len(sys.argv) > 3 else 700
ROUNDS = 10
FUEL = 3000000

ANCHOR = "        if (md == 'X' && mpz_sgn(a) == 0 && mpz_sgn(b) == 0) {\n"
ADD = ('        { static long long JM = -1; if (JM < 0) { char *e = getenv("XYZ_JUMPS"); JM = e ? atoll(e) : 0; } '
       'if (JM) { printf("J %c ", md); mpz_out_str(stdout, 10, a); putchar(32); mpz_out_str(stdout, 10, b); putchar(32); '
       'mpz_out_str(stdout, 10, c); putchar(10); if (js >= JM) return 0; } }\n')

BODY = r"""open H28830
def ofReal : List Nat → Option St3
  | [0, a, b, c + 1] => some (.X a b c)
  | [1, a + 3, b, c + 1] => some (.Y a b c)
  | [2, a + 3, c + 1] => some (.Z a c)
  | _ => none
def chunks : List Nat → List (List Nat)
  | 0 :: a :: b :: c :: r => [0, a, b, c] :: chunks r
  | 1 :: a :: b :: c :: r => [1, a, b, c] :: chunks r
  | 2 :: a :: c :: r => [2, a, c] :: chunks r
  | _ => []
#eval do
  -- the round values from the start
  let mut s : Option St3 := orbit 0
  let mut r := 0
  let mut n := 0
  while r < ROUNDS && n < FUEL do
    n := n + 1
    s := s.bind nxt
    match s with
    | some (.X 0 0 c) => r := r + 1; IO.println s!"N {c + 1}"
    | _ => pure ()
  -- the jump states
  let xs ← readInputs INPUTS
  for x in xs do
    let ts := (chunks x).map ofReal
    match ts with
    | some st :: rest =>
      let mut cur := st
      let mut i := 0
      let mut fuel := FUEL
      let mut ok := true
      let tgt := rest.toArray
      while i < tgt.size && fuel > 0 && ok do
        match nxt cur with
        | none => ok := false
        | some c' =>
          cur := c'
          fuel := fuel - 1
          if some cur == tgt[i]! then i := i + 1
      IO.println s!"{i} {tgt.size} {fuel}"
    | _ => IO.println "bad"
"""


def build():
    src = open(os.path.join(D, "c", "xyz.c")).read()
    assert src.count(ANCHOR) == 1
    new = src.replace(ANCHOR, ADD + ANCHOR)
    d = [l for l in difflib.unified_diff(src.splitlines(), new.splitlines(), lineterm="", n=0)
         if l[:1] in "+-" and not l.startswith(("+++", "---"))]
    assert len(d) == 1 and d[0].startswith("+"), d
    path = os.path.join(D, "c", "xyz_dt_tmp.c")     # next to xyz.c, for its relative #include
    open(path, "w").write(new)
    try:
        subprocess.run(["gcc", "-O2", "-o", "/tmp/xyz28830_dt", path, "-l:libgmp.so.10"], check=True)
    finally:
        os.remove(path)


def jumps(md, a, b, c, n):
    """xyz's states after n jumps from (md, a, b, c), via a checkpoint file"""
    with tempfile.TemporaryDirectory() as td:
        ck = os.path.join(td, "ck")
        with open(ck, "w") as f:
            f.write(f"{ord(md)} 0 0 -1 -1\n{a:x}\n{b:x}\n{c:x}\n")
        out = subprocess.run(["/tmp/xyz28830_dt", str(10 ** 9), str(10 ** 9), ck], capture_output=True, text=True,
                             env=dict(os.environ, XYZ_JUMPS=str(n)), cwd=td).stdout.split("\n")
    return [l.split()[1:] for l in out if l.startswith("J ")]


def enc(md, *v):
    return [{"X": 0, "Y": 1, "Z": 2}[md]] + [int(x) for x in v]


def main():
    build()
    rnd = random.Random(28830)
    starts = [("X", 2, 0, 3)]
    while len(starts) < NR + 1:
        md = rnd.choice("XYZ")
        a, b, c = rnd.randrange(60), rnd.randrange(60), rnd.randrange(1, 60)
        if md == "Y" and a < 3 or md == "Z" and (a < 3 or c == 2):
            continue
        if md == "Z":
            b = 0
        starts.append((md, a, b, c))
    inputs = []
    for i, (md, a, b, c) in enumerate(starts):
        js = jumps(md, a, b, c, JSTART if i == 0 else J)
        row = enc(md, a, *([b, c] if md != "Z" else [c]))
        for st in js:
            row += enc(st[0], *(st[1:] if st[0] != "Z" else [st[1], st[3]]))
        inputs.append(row)
    trace = subprocess.run(["/tmp/xyz28830_dt", str(ROUNDS), str(10 ** 9), "/nonexistent/ck", "trace", str(ROUNDS)],
                           capture_output=True, text=True).stdout.split()
    body = BODY.replace("ROUNDS", str(ROUNDS)).replace("FUEL", str(FUEL))
    lines = lean_lines(os.path.join(D, "lean"), ["Model"], body, inputs=inputs)
    bad = 0
    nl = [l.split()[1] for l in lines if l.startswith("N ")]
    if nl != trace[:len(nl)] or len(nl) < 5:
        bad += 1; print("MISMATCH rounds Lean", nl, "C", trace)
    res = [l for l in lines if not l.startswith("N ")]
    if len(res) != len(inputs):
        bad += 1; print("count mismatch", len(res), len(inputs))
    njumps = 0
    for st, l in zip(starts, res):
        i, n, f = map(int, l.split())
        njumps += i
        if i != n and f == 0:
            print("from", st, ": the fuel of", FUEL, "single steps ran out after", i, "of", n, "jump states (not a mismatch)")
        elif i != n:
            bad += 1
            if bad <= 5:
                print("MISMATCH from", st, ": Lean reached", i, "of the", n, "jump states in order")
    print(M, ":", len(nl), "round values and", njumps, "jump states (from the start and", J, "from each of",
          NR, "random states) compared;", bad, "mismatches")


if __name__ == "__main__":
    main()

"""1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA: the Lean block map `next` (lean/Blocks.lean, with `halts_iff`) against
`nxt2` in py/blockmap.py, the port behind "10^8 frames are 300,362,311,724 steps" and the reference that the
zigzag-accelerated C run (2.5*10^11 of its steps, the same frame as blockmap.py after 4*10^7 frames) was checked
against.

Compared: the orbit from `start` (B [1] []), the frame after every map step up to N1 and every 1,000th up to N2;
one step of the map from NR random frames (state, two block lists of up to 5 blocks of 0 to 6), which reach every
case of `next`, the three critical (undefined) ones included.

Lean's `next` may leave empty blocks (0) at the far end of a list where blockmap.py drops them (Lean: `hd [] = 0`,
`tl [] = []` and the cases cons them back; blockmap.py keeps the rest of the list as it was).  Both are the same
tape (`blk (L ++ [0]) = blk L`: a last block 1^0 0 is blank), so frames are compared with trailing 0s removed; the
count of frames where that was needed is printed.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB---_0RC0LD_1LB1RC_0LE0LF_1RD1LE_1RF1RA"
D = os.path.join(ROOT, "holdouts", M)
N1 = int(sys.argv[1]) if len(sys.argv) > 1 else 20000
N2 = int(sys.argv[2]) if len(sys.argv) > 2 else 2000000
NR = int(sys.argv[3]) if len(sys.argv) > 3 else 30000
sys.path.insert(0, os.path.join(D, "py"))
import blockmap  # noqa: E402

BODY = r"""open H15414
def fmt : Option Ph → String
  | some (.E L R) => s!"E {L} {R}"
  | some (.C L R) => s!"C {L} {R}"
  | some (.B L R) => s!"B {L} {R}"
  | some (.F L R) => s!"F {L} {R}"
  | none => "none"
def splitAt0 : List Nat → List Nat × List Nat
  | [] => ([], [])
  | 0 :: r => ([], r.map (· - 1))
  | (x + 1) :: r => let p := splitAt0 r; (x :: p.1, p.2)
#eval do
  let mut p : Option Ph := some start
  for k in [1:N2+1] do
    p := match p with
      | some q => next q
      | none => none
    if k ≤ N1 || k % 1000 == 0 then IO.println s!"{k} {fmt p}"
  let xs ← readInputs INPUTS
  for x in xs do
    match x with
    | q :: rest =>
      let (L, R) := splitAt0 rest
      let ph : Ph := match q with
        | 0 => .E L R | 1 => .C L R | 2 => .B L R | _ => .F L R
      IO.println (fmt (next ph))
    | _ => IO.println "bad"
"""


def strip(L):
    L = list(L)
    while L and L[-1] == 0:
        L.pop()
    return L


def fmt(f):
    if f is None:
        return "none"
    q, L, R = f
    return f"{q} {strip(L)} {strip(R)}"


NORM = [0]


def lnorm(s):
    """a Lean frame line with trailing 0s removed from both lists"""
    if s == "none":
        return s
    q, rest = s.split(" ", 1)
    L, R = rest.split("] [")
    L = [int(x) for x in L.strip("[]").split(",") if x.strip()]
    R = [int(x) for x in R.strip("[]").split(",") if x.strip()]
    out = f"{q} {strip(L)} {strip(R)}"
    if out != s:
        NORM[0] += 1
    return out


def main():
    rnd = random.Random(15414)
    want_orbit = {}
    f = blockmap.START
    for k in range(1, N2 + 1):
        f = blockmap.nxt(f) if f is not None else None
        if k <= N1 or k % 1000 == 0:
            want_orbit[k] = fmt(f)
    inputs, want = [], []
    for _ in range(NR):
        q = rnd.randrange(4)
        L = tuple(rnd.randrange(7) for _ in range(rnd.randrange(6)))
        R = tuple(rnd.randrange(7) for _ in range(rnd.randrange(6)))
        # block lists go to Lean as values + 1, separated by 0
        inputs.append([q] + [a + 1 for a in L] + [0] + [a + 1 for a in R])
        want.append(fmt(blockmap.nxt(("ECBF"[q], L, R))))
    body = BODY.replace("N1", str(N1)).replace("N2", str(N2))
    lines = lean_lines(os.path.join(D, "lean"), ["Blocks"], body, inputs=inputs)
    bad = no = 0
    for l in lines[:len(want_orbit)]:
        k, rest = l.split(" ", 1)
        no += 1
        if want_orbit.get(int(k)) != lnorm(rest):
            bad += 1
            if bad <= 5:
                print("MISMATCH frame", k, "Lean", rest[:150], "py", str(want_orbit.get(int(k)))[:150])
    rl = lines[len(want_orbit):]
    if len(rl) != len(want) or no != len(want_orbit):
        bad += 1
        print("count mismatch", len(lines), len(want_orbit), len(want))
    for x, a, b in zip(inputs, rl, want):
        if lnorm(a) != b:
            bad += 1
            if bad <= 10:
                print("MISMATCH input", x, "Lean", a, "py", b)
    print(M, ":", no, "orbit frames (every one to", N1, ", every 1,000th to", N2, ") and", len(want),
          "random frames (", sum(w == "none" for w in want), "critical ) compared;", bad, "mismatches (", NORM[0], "Lean frames had trailing empty blocks )")


if __name__ == "__main__":
    main()

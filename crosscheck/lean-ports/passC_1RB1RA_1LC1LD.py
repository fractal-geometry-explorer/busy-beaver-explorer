"""bb6-1RB1RA_1LC1LD (1RB1RA_1LC1LD_1LD0LB_1RE0RF_---1RD_1RA1RB): Lean `passC` (lean/Count.lean, the pass map
with step counts, sound by `passC_sound`) against its port `pass_counted` in py/twoblock.py, which made
"no halt in the first 10^16 steps".

1. The orbit from `K [10] 2`: Lean `passC` pass by pass for NPASS passes, the blocks, last block and steps of every
   pass against `pass_counted`.
2. Random pass starts (1 to 4 blocks of 1..80, last block 1..300): `passC` against `pass_counted`, including None.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

D = os.path.join(ROOT, "bb6-1RB1RA_1LC1LD")
sys.path.insert(0, os.path.join(D, "py"))
import twoblock  # noqa: E402

NPASS = int(sys.argv[1]) if len(sys.argv) > 1 else 3000


def strip(L):
    L = list(L)
    while L and L[-1] == 0:
        L.pop()
    return L


def main():
    rnd = random.Random(47)
    R = [[rnd.randint(1, 300)] + [rnd.randint(1, 80) for _ in range(rnd.randint(1, 4))] for _ in range(3000)]
    body = f"""open BB6c
def fmtOut (r : Option (Out × Nat)) : String :=
  match r with
  | some (.pass ls n, s) => s!"pass {{ls}} {{n}} {{s}}"
  | some (.halt, s) => s!"halt {{s}}"
  | some (.go _, s) => s!"go {{s}}"
  | none => "none"
#eval do
  let mut ls : List Nat := [10]
  let mut n := 2
  for i in [1:{NPASS + 1}] do
    let r := passC 1000000000 ls n
    IO.println s!"O {{i}} {{fmtOut r}}"
    match r with
    | some (.pass ls' n', _) => ls := ls'; n := n'
    | _ => return
#eval do
  for x in (← readInputs INPUTS) do
    IO.println s!"R {{fmtOut (passC 1000000000 x.tail x.head!)}}"
"""
    lines = lean_lines(os.path.join(D, "lean"), ["Count"], body, inputs=R)
    bad = no = nr = 0
    ls, n = [10], 2
    fmt = lambda r: "none" if r is None else f"pass {strip(r[0])} {r[1]} {r[2]}"
    lfmt = lambda s: s if not s.startswith("pass") else (lambda p: f"pass {strip(eval(p[0]))} {p[1]} {p[2]}")(
        s[5:].rsplit(" ", 2))
    ri = iter(R)
    for line in lines:
        tag, rest = line.split(" ", 1)
        if tag == "O":
            i, got = rest.split(" ", 1)
            want = twoblock.pass_counted(ls, n)
            no += 1
            if lfmt(got) != fmt(want):
                bad += 1
                print("MISMATCH orbit pass", i, ls, n, "lean", got, "port", want)
                break
            ls, n = want[0], want[1]
        else:
            x = next(ri)
            want = twoblock.pass_counted(x[1:], x[0])
            nr += 1
            g = lfmt(rest)
            if g.startswith("halt") and want is None:
                continue
            if g != fmt(want):
                bad += 1
                if bad < 10:
                    print("MISMATCH random", x[1:], x[0], "lean", rest, "port", want)
    print("bb6-1RB1RA_1LC1LD:", no, "passes of the orbit and", nr, "random pass starts compared;", bad, "mismatches")


if __name__ == "__main__":
    main()

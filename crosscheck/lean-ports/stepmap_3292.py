"""1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC: two Lean maps against their Python twins.

* `stepMap` / `orbit` (lean/Reduction.lean, with `halts_iff`; zone simulator proved by lean/Zone.lean) against
  `step_map` in py/zonemap.py, behind "orbit of the Lean step map: 40,000 steps, never stuck": the orbit from the
  wall at step 10,206 with N = 48, every step for R1 steps (N in full for FULL steps, then mod 10^12; the wall in
  full).
* `mstepN` / `morbit` (lean/Stack.lean, lean/Model.lean, the counter-stack model of `not_halts_of_model`) against
  `stepN` in py/stackmodel.py, which py/modelorbit.py iterates for "the integer orbit: 3,000,000 steps" (Lean's
  kernel checks the first 50,000): the orbit from K(2), N = 48, every step to R2, every 100th to R3.  An item
  `.o k` / `.c k` is stackmodel's (k, False) / (k, True).
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

M = "1RB1LF_1LC1RD_1RA1LA_0RA0RE_0RC---_1RF0LC"
D = os.path.join(ROOT, "holdouts", M)
R1 = int(sys.argv[1]) if len(sys.argv) > 1 else 40000
R2 = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
R3 = int(sys.argv[3]) if len(sys.argv) > 3 else 300000
FULL = 2000
sys.path.insert(0, os.path.join(D, "py"))
import zonemap  # noqa: E402
import stackmodel  # noqa: E402

BODY = r"""open H3292 TM.Zone
def bits (T : List Bool) : String := String.join (T.map fun b => if b then "1" else "0")
def its (ws : List It) : String := ",".intercalate (ws.map fun | .o k => s!"o{k}" | .c k => s!"c{k}")
#eval do
  let mut o : Res (List Bool × Nat) := orbit 0
  for i in [1:R1+1] do
    o := match o with
      | .next p => stepMap p
      | r => r
    match o with
    | .next (W, N) => IO.println s!"s {bits W} {if i ≤ FULL then N else N % 10^12}"
    | .halt => IO.println "s halt"
    | .stuck => IO.println "s stuck"
  let mut m := morbit 0
  for i in [1:R3+1] do
    m := m.bind fun p => mstepN p.1 p.2
    if i ≤ R2 || i % 100 == 0 then
      match m with
      | some (ws, N) => IO.println s!"m {i} {its ws} {if i ≤ FULL then N else N % 10^12}"
      | none => IO.println s!"m {i} none"
"""


def main():
    sys.set_int_max_str_digits(0)
    lines = lean_lines(os.path.join(D, "lean"), ["Model", "Reduction"],
                       BODY.replace("R1", str(R1)).replace("R2", str(R2)).replace("R3", str(R3)).replace("FULL", str(FULL)))
    s_l = [l for l in lines if l.startswith("s ")]
    m_l = [l for l in lines if l.startswith("m ")]
    bad = 0
    W, N = zonemap.START
    for i, l in enumerate(s_l, start=1):
        r = zonemap.step_map(W, N)
        if len(r) == 1:
            w = "s " + r[0]
        else:
            W, N = r
            w = f"s {''.join(map(str, W))} {N if i <= FULL else N % 10 ** 12}"
        if l != w:
            bad += 1
            print("MISMATCH step map, step", i, "Lean", l[:120], "zonemap", w[:120])
            break
    # stackmodel keeps the top of the stack last; the Lean list has it first
    lv, N = [(2, False)], 48
    want = []
    for i in range(1, R3 + 1):
        r = stackmodel.stepN(lv, N) if lv is not None else None
        lv, N = (None, None) if r is None else r
        if i <= R2 or i % 100 == 0:
            if lv is None:
                want.append(f"m {i} none")
            else:
                want.append(f"m {i} {','.join(('c' if c else 'o') + str(k) for k, c in reversed(lv))} "
                            f"{N if i <= FULL else N % 10 ** 12}")
    for a, b in zip(m_l, want):
        if a != b:
            bad += 1
            print("MISMATCH model", "Lean", a[:120], "stackmodel", b[:120])
            break
    if len(s_l) != R1 or len(m_l) != len(want):
        bad += 1; print("count mismatch", len(s_l), len(m_l), len(want))
    print(M, ":", len(s_l), "steps of the step map and", len(m_l), "states of the model orbit (every step to", R2,
          ", every 100th to", R3, ") compared;", bad, "mismatches")


if __name__ == "__main__":
    main()

"""1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA: Lean `next` (lean/Map.lean, the map of `halts_iff`) and `nextAll`
(lean/MapAll.lean, with the odd cases and the corner table) against `step` in py/emap.py, the port behind
"no halt in the first 10^6 passes" (`emap.py far`).

Inputs: every U/V(a, b) with a < 80, b < 90; 4,000 random ones with a, b < 10^6; and the orbit from U(4, 3)
for NORBIT map steps (Lean iterates `next`, Python `step`).  Events with a = 0 or b = 0 are outside the map (Lean gives none; emap has extra
rules there; the orbit never gets there, `orbit_inv`) and are only counted.  Compared: the next event (tag, a, b); the halting
events (a = 0 mod 4, b = 1), where Lean gives none and emap.step "HALT"; and the cases emap leaves to direct
simulation (step None), where Lean `next` must be none too (odd a) and `nextAll` gives what `emap.direct` finds.
"""
import sys, os, random
sys.set_int_max_str_digits(0)
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from leanrun import lean_lines, ROOT

D = os.path.join(ROOT, "holdouts", "1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA")
sys.path.insert(0, os.path.join(D, "py"))
import emap  # noqa: E402

NORBIT = int(sys.argv[1]) if len(sys.argv) > 1 else 20000


def main():
    rnd = random.Random(47)
    X = [(t, a, b) for t in (0, 1) for a in range(80) for b in range(90)]
    X += [(rnd.randint(0, 1), rnd.randrange(10 ** 6), rnd.randrange(10 ** 6)) for _ in range(4000)]
    body = f"""open H13743
def tagOf (t : Nat) : Tag := if t = 0 then .U else .V
def fmt (r : Option (Tag × Nat × Nat × Nat)) : String :=
  match r with
  | some (F, a, b, _) => s!"{{if F = .U then "U" else "V"}} {{a}} {{b}}"
  | none => "none"
#eval do
  for x in (← readInputs INPUTS) do
    match x with
    | [t, a, b] => IO.println s!"X {{fmt (next (tagOf t) a b)}} | {{fmt (nextAll (tagOf t) a b)}}"
    | _ => pure ()
#eval do
  let mut F := Tag.U
  let mut a := 4
  let mut b := 3
  for i in [1:{NORBIT + 1}] do
    match next F a b with
    | some (F', a', b', _) =>
      F := F'; a := a'; b := b'
      if i % 1000 = 0 || i ≤ 2000 then IO.println s!"O {{i}} {{fmt (some (F, a, b, 0))}}"
    | none => IO.println s!"O {{i}} none"; return
"""
    lines = lean_lines(os.path.join(D, "lean"), ["MapAll"], body, inputs=[list(x) for x in X])
    bad = n = nd = ood = 0
    xi = iter(X)
    py = lambda r: "none" if r in (None, "HALT") else f"{r[0]} {r[1]} {r[2]}"
    t, a, b = "U", 4, 3
    i = 0
    for line in lines:
        tag, rest = line.split(" ", 1)
        if tag == "X":
            tt, a0, b0 = next(xi)
            T = "UV"[tt]
            ln, la = rest.split(" | ")
            r = emap.step(T, a0, b0)
            if a0 == 0 or b0 == 0:
                # outside the map's domain (the orbit keeps a >= 2 and b >= 1, `orbit_inv`): Lean gives none, emap
                # has rules of its own there; counted, not compared
                ood += ln == "none" and la == "none"
                continue
            n += 1
            if r is None:
                nd += 1
                ok = ln == "none" and (a0 % 2 == 1) and la == py(emap.direct(T, a0, b0))
            else:
                ok = ln == py(r) if a0 % 2 == 0 else (ln == "none" and la == py(r))
                ok = ok and la == py(r)
            if not ok:
                bad += 1
                if bad < 10:
                    print("MISMATCH", T, a0, b0, "lean next/nextAll:", rest, "emap:", r)
        else:
            k, got = rest.split(" ", 1)
            k = int(k)
            while i < k:
                r = emap.step(t, a, b)
                t, a, b = r
                i += 1
            if got != py((t, a, b)):
                bad += 1
                print("MISMATCH orbit step", k, "lean", got[:80], "emap", py((t, a, b))[:80])
                break
    print("1RB0LC_0LC1RF_1LE1RD_0RC1RC_0LA1LA_---1RA:", n, "events (", nd, "by direct simulation) and the orbit to",
          i, "map steps compared;", bad, "mismatches;", ood, "events with a = 0 or b = 0 left out (Lean none there)")


if __name__ == "__main__":
    main()

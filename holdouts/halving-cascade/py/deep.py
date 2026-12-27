"""Writes lean/Rhythms.lean and lean/Deep.lean (the long runs of the nine machines in Lean) from the tables in lean/Nine.lean.
usage: python3 holdouts/halving-cascade/py/deep.py"""
import os, re

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean")
nine = open(os.path.join(HERE, "Nine.lean")).read()
machines = re.findall(r"/-- `(\S+)`[^/]*-/\ndef (H\d+) ", nine)

rhythms = """import Ground
import Nine

/-!
# The rhythms of the nine machines, for the fast run of `Ground.lean`

Written by `py/deep.py`.  On alternating ground the core's states go round `b c a b` to the right and `f a` to the left.
-/

namespace Deep

open TM Core Ground Nine

"""
deep = """import Rhythms

/-!
# Long runs of the nine machines from blank tape, without a halt

Written by `py/deep.py`.  Evaluated with `native_decide` on the simulator proved exact in `Ground.lean`; `check_deep.sh` loads
compiled code for it.
-/

namespace Deep

open TM Core Ground Nine

/-- A machine makes `N` steps if its mirror image does. -/
theorem of_mir {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {N : Nat}
    (h : ∃ c, steps (mir δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_mir (mir δ) N (blankCfg q)
  rw [mirC_blank, mir_mir, hc] at this
  exact ⟨_, this⟩

"""
for text, h in machines:
    table, b, c, a, f, f2 = re.search(
        r"theorem %s_core : IsCore (\(mir \w+\)|\w+) "
        r"\(fun \| .b => St.(.) \| .c => St.(.) \| .a => St.(.) \| .f => St.(.)\) St.(.)" % h, nine).groups()
    # with a detour (f2 not f) the way left is not one cell per step, so it is not jumped, and the run is shorter
    left = f".{f}, false => 1 | .{a}, true => 1 | _, _ => 0" if f == f2 else "_, _ => 0"
    steps = 10**12 if f == f2 else 10**8
    rhythms += f"""/-- `{text}` -/
def {h}r : Rhythm {table} where
  R := fun s v => match s, v with
    | .{b}, false => 2 | .{c}, true => 2 | .{a}, false => 2 | .{b}, true => 2 | _, _ => 0
  L := fun s v => match s, v with
    | {left}
  hR := by intro s v; cases s <;> cases v <;> decide
  hL := by intro s v; cases s <;> cases v <;> decide

def {h}run (N : Nat) : Bool := makes {h}r N N 0 (start .A)

"""
    proof = f"runs_of_makes {h}r (by native_decide : {h}run {steps} = true)"
    if table.startswith("("):
        proof = f"of_mir ({proof})"
    deep += f"""/-- `{text}` -/
theorem {h}_runs : ∃ c, steps {h} {steps} (blankCfg .A) = some c :=
  {proof}

"""
open(os.path.join(HERE, "Rhythms.lean"), "w").write(rhythms + "end Deep\n")
open(os.path.join(HERE, "Deep.lean"), "w").write(deep + "#print axioms H5380_runs\n\nend Deep\n")

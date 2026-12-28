"""Writes lean/WallNine.lean and lean/Walls1.lean to Walls9.lean (the long runs wall by wall) from lean/Nine.lean.

The runs are in nine files, one per machine, so that they can be checked at the same time.  The ninth machine, H28668, takes a detour on its way back
from a wall; its program is in Detour.lean, which is not written here.
"""
import os
import re

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean")
text = open(os.path.join(HERE, "Nine.lean")).read()
nine = '''import Play
import Nine

/-!
# The nine machines, wall by wall: eight of them

Written by `py/walls.py` from `Nine.lean`.  Here are the programs, so that they can be compiled; `Walls1.lean` to `Walls8.lean` evaluate them.
-/

namespace WallNine

open TM Core Nine Walls

def ix : St → Nat | .A => 0 | .B => 1 | .C => 2 | .D => 3 | .E => 4 | .F => 5

/-- A machine makes `N` steps if its mirror image does. -/
theorem of_mir {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {N : Nat}
    (h : ∃ c, steps (mir δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_mir (mir δ) N (blankCfg q)
  rw [mirC_blank, mir_mir, hc] at this
  exact ⟨_, this⟩
'''
k = 0
for tnf, h, mir, b, c, a, f in re.findall(
        r"/-- `(\S+)`.*?theorem (\w+)_core : IsCore (\(mir \w+\)|\w+) \(fun \| \.b => St\.(\w) \| \.c => St\.(\w) \| \.a => St\.(\w) \| \.f => St\.(\w)\)", text, re.S):
    k += 1
    n = {"H144929": 10**15, "H28668": 3 * 10**15}.get(h, 10**17)
    module, space = ("Detour", "Detour") if h == "H28668" else ("WallNine", "WallNine")
    if h != "H28668":
        nine += f'''
/-- `{tnf}`: at least `N` steps counted. -/
def {h}walls (N : Nat) : Bool := decide (N ≤ play {mir} .{b} .{a} .{f} ix .A 200000 N)

theorem {h}walls_sound {{N : Nat}} (h : {h}walls N = true) : ∃ c, steps {h} N (blankCfg St.A) = some c :=
  {"of_mir (" if mir != h else ""}play_ok (c := St.{c}) (by constructor <;> rfl) (of_decide_eq_true h){")" if mir != h else ""}
'''.replace("(c := ", "(s := ")
    open(os.path.join(HERE, f"Walls{k}.lean"), "w").write(f'''import {module}

/-!
# A long run from blank tape, wall by wall, without a halt

Written by `py/walls.py`.  Evaluated with `native_decide` on the program proved exact in `Play.lean`; `check_walls.sh` loads compiled code for it.
-/

namespace {space}

open TM Nine

/-- `{tnf}` -/
theorem {h}_runs : ∃ c, steps {h} {n} (blankCfg St.A) = some c :=
  {h}walls_sound (by native_decide : {h}walls {n} = true)
#print axioms {h}_runs

end {space}
''')
assert k == 9
open(os.path.join(HERE, "WallNine.lean"), "w").write(nine + "\nend WallNine\n")

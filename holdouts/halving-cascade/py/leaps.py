"""Writes lean/Edges.lean and lean/Leapt1.lean to Leapt9.lean (the long runs from defect to defect) from lean/NineChain.lean.

The runs are in nine files, one per machine, so that they can be checked at the same time.  The mirrored machine H144929 collects far more defects than
the others and takes about ten times as long for the same number of steps, so its bound is smaller.
"""
import os
import re

HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "lean")
text = open(os.path.join(HERE, "NineChain.lean")).read()


def rows(s):
    """A configuration written with `cons`, `tail` and `blank`, written with rows."""
    s = s.replace("tail L", "(pop L).2").replace("(L 0)", "(pop L).1").replace("cons", "push")
    return s.replace("blank", "⟨false, 0, []⟩")


edges = '''import Leaps
import NineChain

/-!
# The ends of the tape of the nine machines, for the runs from defect to defect

Written by `py/leaps.py` from `NineChain.lean`: the blank right end as a move on rows, and the run from blank tape.
-/

namespace Leapt

open TM Core Ground Nine
'''
runs = '''import Edges

/-!
# Long runs of the nine machines from blank tape, defect by defect, without a halt

Written by `py/leaps.py`.  Evaluated with `native_decide` on the program proved exact in `Leaps.lean`; `check_leapt.sh` loads
compiled code for it.
-/

namespace Leapt

open TM Core Ground Nine
'''
files = {i: runs for i in range(1, 10)}
k = 0
for part in text.split("/-- `")[1:]:
    tnf = part[:part.index("`")]
    if "_" not in tnf:
        continue
    m = re.search(r"def (\w+)_E : End := fun L => (.*)", part)
    h, end = m.group(1), m.group(2)
    f2 = re.search(r"_e (St\.\w) ", part).group(1)
    mir = "(mir %s)" % h in part
    d = "(mir %s)" % h if mir else h
    start = re.search(r"\(blankCfg St\.A\) (⟨.*⟩) := by", part).group(1)
    n0, c0 = re.search(r"\(n0 := (\d+)\) \(d := (⟨.*⟩)\)\n", part).groups()
    k += 1
    file, n = k, 10**14 if h == "H144929" else 10**15
    edges += f'''
/-- `{tnf}` -/
def {h}g : Edge {h}_E where
  e := fun L => {rows(end)}
  h := fun l => by simp [Conf.cfg, {h}_E, push_cells, pop_cells l, empty_cells]

def {h}s : Conf Role := {rows(start)}

/-- The run counts `N` moves of the core. -/
def {h}leaps (N : Nat) : Bool :=
  match detour {h}g 10000 0 {h}s with
  | some (k, z) => play {h}g N N k z
  | none => false

theorem {h}leaps_sound {{N : Nat}} (h : {h}leaps N = true) : ∃ c, steps {d} N (blankCfg St.A) = some c :=
  runs_of_play (e := {h}_e) (f2 := {f2}) (by core_tac) {h}_end {h}g (n0 := {n0}) (d := {c0}) (c := {start}) (x := {h}s)
    (by simp [steps, step, {h}, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩
    (by simp [Conf.cfg, {h}s, push_cells, empty_cells]) h
'''
    proof = f"{h}leaps_sound (by native_decide : {h}leaps {n} = true)"
    files[file] += f'''
/-- `{tnf}` -/
theorem {h}_runs : ∃ c, steps {h} {n} (blankCfg St.A) = some c :=
  {"of_mir (%s)" % proof if mir else proof}
#print axioms {h}_runs
'''
edges = edges.replace("open TM Core Ground Nine\n", '''open TM Core Ground Nine

set_option linter.unusedSimpArgs false

theorem empty_cells : Row.cells ⟨false, 0, []⟩ = blank := rfl

/-- A machine makes `N` steps if its mirror image does. -/
theorem of_mir {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {q : Q} {N : Nat}
    (h : ∃ c, steps (mir δ) N (blankCfg q) = some c) : ∃ c, steps δ N (blankCfg q) = some c := by
  obtain ⟨c, hc⟩ := h
  have := steps_mir (mir δ) N (blankCfg q)
  rw [mirC_blank, mir_mir, hc] at this
  exact ⟨_, this⟩
''')
open(os.path.join(HERE, "Edges.lean"), "w").write(edges + "\nend Leapt\n")
for i, t in files.items():
    open(os.path.join(HERE, f"Leapt{i}.lean"), "w").write(t + "\nend Leapt\n")

"""Writes lean/NineChain.lean: the four-stage chain (lean/Chain.lean) for the nine machines.  Run from the repository root."""
import os, re, sys
sys.path.insert(0, 'holdouts/halving-cascade/py')
from core_search import tab
src = open('holdouts/halving-cascade/lean/Nine.lean').read()
B = lambda v: 'true' if v else 'false'


def tape(cells, end):
    for v in reversed(cells):
        end = f'(cons {B(v)} {end})'
    return end


def run(T, mir, state, cells, stop):
    """Steps from `state` at cell 0 (cell -1 is a 1 that is not read) until stop(state, head, step)."""
    t, o, s, n = dict(cells), 0, state, 0
    while not (n and stop(s, o, n)) and not (n == 0 and stop(s, o, n)):
        w, d, q = T[s, t.get(o, 0)]
        t[o] = w; o += 1 if (d == 'R') != mir else -1; s = q; n += 1
    return t, o, s, n


out = '''import Nine
import Chain

/-!
# The chain in the nine machines

Written by `py/nine_chain.py`.  For each machine: what it does when `c` runs into the blank end (`…_end`), and the result:
**if it halts from blank tape, it came through S1, S2, S3 and then `c> 0 0 R`, with the same tape `R` behind each time**
(`…_chain`; for the mirrored ones the statement is about the table with left and right exchanged).
-/

namespace Nine

open TM Core

set_option linter.unusedSimpArgs false

theorem blank_at (n : Nat) : blank n = false := rfl

/-- `Good` for tapes with few cells written. -/
macro "good" : tactic => `(tactic| (
  refine ⟨fun o => ?_, fun _ h => ?_, fun h => ?_⟩
  · dsimp only at o
    repeat (first
      | exact occ_blank o (fun h => by obtain ⟨_, _, j, h⟩ := h; cases h)
      | (rcases occ_cons o with h | o
         · obtain ⟨h0, h1, j, h2⟩ := h
           first | cases h0; done | cases h1; done | (match j with | 0 => cases h2 | 1 => cases h2 | j + 2 => cases h2)))
  · simp_all [cons_zero, cons_one, blank_at]
  · first | cases h | simp_all))

'''
out = out  # the text above is the file's head
for part in src.split('/-- `')[1:]:
    m = part.split('`')[0]
    if not re.fullmatch(r'[01A-FLR_-]+', m):
        continue
    name = re.search(r'theorem (H\d+)_core', part).group(1)
    mir = '(mir ' in part.split('_core')[1]
    e = re.search(r'\(fun \| \.b => St\.(\w) \| \.c => St\.(\w) \| \.a => St\.(\w) \| \.f => St\.(\w)\) St\.(\w)', part)
    r, f2 = e.groups()[:4], e.group(5)
    T = tab(m, 0)
    role = {ord(q) - 65: 'bcaf'[i] for i, q in enumerate(r)}
    d = f'(mir {name})' if mir else name
    # the turn at the blank end: until the head leaves the three new cells
    t, o, s, n = run(T, mir, ord(r[1]) - 65, {}, lambda s, o, n: o < 0 or o > 2)
    new = [t[i] for i in range(3)]
    st = role.get(s, 'f')
    E = (f'⟨{tape(new[::-1], "L")}, blank, .{st}⟩' if o > 2 else f'⟨tail L, cons (L 0) {tape(new, "blank")}, .{st}⟩')
    via = role.get(s) is None
    assert not via or (chr(65 + s) == f2 and new[0] == 0)
    # the start: until the first configuration of the core
    t, o, s, k = run(T, mir, 0, {}, lambda s, o, n: s in role and (role[s] != 'c'))
    lo, hi = min([o, *t]), max([o, *t])
    left = [t.get(i, 0) for i in range(o - 1, lo - 1, -1)]
    right = [t.get(i, 0) for i in range(o, hi + 1)] if any(t.get(i, 0) for i in range(o, hi + 1)) else []
    x = f'⟨{tape(left, "blank")}, {tape(right, "blank")}, .{role[s]}⟩'
    c = f'⟨{tape(left, "blank")}, {tape(right, "blank")}, St.{chr(65 + s)}⟩'
    pre = 'rw [halts_blank_mir] at h\n  ' if mir else ''
    out += f'''/-- `{m}` -/
def {name}_e : Role → St
  | .b => St.{r[0]} | .c => St.{r[1]} | .a => St.{r[2]} | .f => St.{r[3]}

def {name}_E : End := fun L => {E}

theorem {name}_end : HasEnd {d} {name}_e St.{f2} {name}_E := fun L =>
  ⟨{n}, _, by decide, rfl, rfl, by simp [{name}_E, tail_cons, tail_blank, cons_false_blank], {'Or.inr ⟨rfl, rfl, rfl⟩' if via else 'Or.inl rfl'}⟩

theorem {name}_good : GoodEnd {name}_E := by
  intro L hL
  simp only [{name}_E, hL]
  good

theorem {name}_chain (h : Halts {name} (blankCfg St.A)) :
    GoesThrough {d} {name}_e St.{f2} {name}_E (blankCfg St.A) {x} := by
  {pre}exact halts_chain {d} (e := {name}_e) (by core_tac) {name}_end {name}_good (n0 := {k}) (d := {c})
    (by simp [steps, step, {name}, mir, blankCfg, blank_at, cons_zero, tail_cons, tail_blank]) ⟨rfl, rfl, Or.inl rfl⟩ (by good) h

'''
open('holdouts/halving-cascade/lean/NineChain.lean', 'w').write(out + 'end Nine\n')

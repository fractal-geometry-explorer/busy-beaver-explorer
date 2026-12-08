import Conv

/-!
# 1RB---_0LC0RB_1RA1LD_1LE1LF_1LB0LF_0RC0LA: a counter of the candidate invariant `InvC 2000` whose epoch is impure

`wbad = Pre ++ o^10 ++ o^9 i^6 D o` satisfies `invC 2000` (it starts with `Pre`, has excess 17, every prefix has
excess at most 17, and `S` of its head is about 12). The computed epoch (`evEpoch`, sound by `evEpoch_sound`) takes
it to `B1`, which is not a pure counter: its 65th four-cell block is `0001` (the widget left by the epoch's `110`
visit is still there). So `InvC 2000` is not kept by one epoch; the token-level walk (`window/conv/` scripts) and the
cell-level program `py/vx.py` both show the counter is still impure after the second and third epochs and pure
again after the fourth, so the two-epoch form `CounterLemma2` fails as well. (A formal refutation of
`CounterLemma2` would also need that `Epoch` is a function of its first argument, which is not proved here.)

Why: the top `ooooooooo iiiiii D o` after the first 2047 visits lets the new counter climb to excess 16-17 twice
(conversion automaton, `Conv.lean`), and each widget step there costs about `2^16` visits.
-/

namespace H128426

open TM

def wbad : List Tok := Pre ++ List.replicate 10 .o ++ List.replicate 9 .o ++ List.replicate 6 .i ++ [.D, .o]

theorem invC_wbad : invC 2000 wbad = true := by decide +kernel

/-- The counter after the computed epoch. -/
def B1 : List Bool := [false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, true, true, false, false, false, true, true, false, true, true, false, false, false, true, true, false, false, true, true, false, false, true, true, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, true, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, true, true, false, false, false, true, false, false, false, true, false, false, false, false, true, true, false, false, false, true, true]

theorem evEpoch_wbad : evEpoch (enc wbad) = some B1 := by decide +kernel

theorem epoch_wbad : Epoch (app (enc wbad) blank) (app B1 blank) := evEpoch_sound evEpoch_wbad

theorem app_blank_get : ∀ (l : List Bool) (n : Nat), app l blank n = l.getD n false
  | [], n => rfl
  | a :: l, 0 => rfl
  | a :: l, n + 1 => by simp [app_cons, cons_succ, app_blank_get l n]

/-- The four-cell blocks of a pure counter are tokens or blank. -/
def blockOK (a b c d : Bool) : Bool :=
  [a, b, c, d] == Tok.D.bits || [a, b, c, d] == Tok.o.bits || [a, b, c, d] == Tok.i.bits ||
    [a, b, c, d] == [false, false, false, false]

theorem enc_blocks : ∀ (w : List Tok) (k : Nat),
    blockOK ((enc w).getD (4 * k) false) ((enc w).getD (4 * k + 1) false) ((enc w).getD (4 * k + 2) false)
      ((enc w).getD (4 * k + 3) false) = true
  | [], k => by simp [enc, blockOK]
  | t :: w, 0 => by cases t <;> simp [enc, Tok.bits, blockOK]
  | t :: w, k + 1 => by
    have := enc_blocks w k
    have e : ∀ j, (enc (t :: w)).getD (4 * (k + 1) + j) false = (enc w).getD (4 * k + j) false := by
      intro j
      cases t <;> simp [enc, Tok.bits, show 4 * (k + 1) + j = (4 * k + j) + 4 by omega]
    have e0 := e 0; have e1 := e 1; have e2 := e 2; have e3 := e 3
    simp only [Nat.add_zero] at e0
    rw [e0, e1, e2, e3]; exact this

/-- `B1` is not a pure counter. -/
theorem B1_impure : ¬ ∃ w : List Tok, app B1 blank = app (enc w) blank := by
  rintro ⟨w, hw⟩
  have h : ∀ n, B1.getD n false = (enc w).getD n false := fun n => by
    rw [← app_blank_get, ← app_blank_get, hw]
  have := enc_blocks w 64
  rw [← h, ← h, ← h, ← h] at this
  revert this
  decide

theorem not_invC_B1 (C : Nat) : ¬ InvC C (app B1 blank) := by
  rintro ⟨w, _, hw⟩
  exact B1_impure ⟨w, hw⟩

end H128426

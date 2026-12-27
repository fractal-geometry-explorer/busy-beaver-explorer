import HaltPred

/-! The only ways into the halt of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE from blank tape.

`HaltPred.lean` lists two windows two steps before a halt, `B> 0 0 1` and `0 D> 0`.  The second never occurs in the run:
D is entered only from C on a 0, which writes a 1 and moves right, so the cell left of D is 1.  Hence the machine halts
from blank tape if and only if the run reaches `B> 0 0 1`. -/

namespace H124869

open TM

/-- One step into D leaves a 1 to the left of the head. -/
theorem step_D_left (c d : Config) (h : step c = some d) (hd : d.st = .D) : d.l 0 = true := by
  obtain ⟨l, r, s⟩ := c
  cases s <;> cases hr : r 0 <;>
    simp only [step, TM.step, trans, hr, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> simp_all

/-- Whenever the run from blank tape is in D, the cell left of the head is 1. -/
theorem D_left (n : Nat) (c : Config) (h : steps n init = some c) (hd : c.st = .D) : c.l 0 = true := by
  cases n with
  | zero =>
    have e : init = c := by simpa [steps, TM.steps] using h
    subst e
    exact absurd hd (by simp [init, TM.blankCfg])
  | succ n =>
    obtain ⟨b, _, h2⟩ := steps_split n 1 init c h
    refine step_D_left b c ?_ hd
    cases hs : TM.step trans b with
    | none => simp [TM.steps, hs] at h2
    | some d => simpa [TM.steps, step, hs] using h2

/-- The machine halts from blank tape if and only if the run reaches B on `0 0 1`. -/
theorem halts_blank_iff_B : HaltsFromBlank ↔
    ∃ n c, steps n init = some c ∧ c.st = .B ∧ c.r 0 = false ∧ c.r 1 = false ∧ c.r 2 = true := by
  constructor
  · intro hh
    obtain ⟨n, c, h, hw | ⟨hs, w0, _⟩⟩ := halts_blank_pred_2 hh
    · exact ⟨n, c, h, hw⟩
    · have := D_left n c h hs
      simp_all
  · rintro ⟨n, c, h, hw⟩
    obtain ⟨c', h2, hn⟩ := (halt_iff_2 c).2 (Or.inl hw)
    exact ⟨n + 2, c', TM.steps_seq trans h h2, hn⟩

end H124869

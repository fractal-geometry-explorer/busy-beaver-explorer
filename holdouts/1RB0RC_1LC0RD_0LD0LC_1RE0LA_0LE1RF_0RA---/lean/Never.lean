import Sweep
import Blank

/-!
# 1RB0RC_1LC0RD_0LD0LC_1RE0LA_0LE1RF_0RA---: never halts if every sample point is a proved sweep

A *sample point* is a configuration in state D with nothing written to the left of the head and the head on a 1:
`⟨blank, R, D⟩` with `R 0 = true`. `Cov R` says that `R` is the start of one of the sweeps of `Sweep.lean`: the first
run of blocks `(1000)^(x+1)`, any carried walls `10011 (1000)^g`, then one of the bounce words, an overflow (at the
end of the tape or inside it), a single `0`, or the tape left by an overflow. Each such sweep ends at the next sample
point after at least one step (`next`), so if every sample point from step 5,477 on (the first one after the last
uncovered sweep, at step 5,056) is `Cov`, the run from blank tape never halts (`never_halts_of_cov`).

`c/cov.c` checks the hypothesis on the run: every sample point from step 5,477 up to 10^11 steps is `Cov`.
-/

namespace H144992

open TM

/-- A sample point. -/
abbrev Sample (R : Tape) : Config := ⟨blank, R, .D⟩

/-- The tapes at which a sweep of `Sweep.lean` starts. -/
inductive Cov : Tape → Prop
  | w0 (x : Nat) (gs : List Nat) (R : Tape) : Cov (rep (x + 1) c (CH w3 gs (app [true, false, false, true, true, false] R)))
  | w4 (x : Nat) (gs : List Nat) (R : Tape) :
      Cov (rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, false, false] R)))
  | w4w3 (x : Nat) (gs : List Nat) (R : Tape) :
      Cov (rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, false, true, true] R)))
  | w4w4 (x : Nat) (gs : List Nat) (R : Tape) : Cov (rep (x + 1) c
      (CH w3 gs (app [true, false, false, true, false, true, false, false, true, false, true, false, false, false] R)))
  | one1 (x : Nat) (gs : List Nat) (R : Tape) : Cov (rep (x + 1) c (CH w3 gs (app [true, true] R)))
  | m101 (x : Nat) (gs : List Nat) (R : Tape) : Cov (rep (x + 1) c (CH w3 gs (app [true, false, true, false, false, false] R)))
  | ov (x : Nat) (gs : List Nat) : Cov (rep (x + 1) c (CH w3 gs (app [true, false, false, true] blank)))
  | ov000 (x : Nat) (gs : List Nat) (R : Tape) :
      Cov (rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, false, false] R)))
  | ov010 (x : Nat) (gs : List Nat) (R : Tape) :
      Cov (rep (x + 1) c (CH w3 gs (app [true, false, false, true, false, true, false, true, false, false, false] R)))
  | z (x g : Nat) (gs : List Nat) (R : Tape) : Cov (rep (x + 1) c (CH w3 (gs ++ [g + 1]) (app [false, true, false, false, false] R)))
  | z0 (h : Nat) (R : Tape) : Cov (rep (h + 2) c (app [false, true, false, false, false] R))
  | hat (R : Tape) : Cov (app [true, false, false, true, true, false, false, false] R)

/-- From every `Cov` sample point the machine reaches another sample point, in at least one step. -/
theorem next {R : Tape} : Cov R → ∃ R', R' 0 = true ∧ Reach1 (Sample R) (Sample R')
  | .w0 x gs R => ⟨_, rfl, chain_w0 x gs R⟩
  | .w4 x gs R => ⟨_, rfl, chain_w4 x gs R⟩
  | .w4w3 x gs R => ⟨_, rfl, chain_w4w3 x gs R⟩
  | .w4w4 x gs R => ⟨_, rfl, chain_w4w4 x gs R⟩
  | .one1 x gs R => ⟨_, rfl, chain_one1 x gs R⟩
  | .m101 x gs R => ⟨_, rfl, chain_m101 x gs R⟩
  | .ov x gs => ⟨_, rfl, sweep_overflow x gs⟩
  | .ov000 x gs R => ⟨_, rfl, sweep_overflow_000 x gs R⟩
  | .ov010 x gs R => ⟨_, rfl, sweep_overflow_010 x gs R⟩
  | .z x g gs R => ⟨_, rfl, sweep_z x g gs R⟩
  | .z0 h R => ⟨_, rfl, sweep_z0 h R⟩
  | .hat R => ⟨_, rfl, ⟨42, s_hat R⟩⟩

/-- The tape at the sample point at step 5,477 of the run from blank tape. -/
def T0 : List Bool := [
  true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, false, true, false, false, false,
  true, false, false, false, true, false, false, false, true, false, false, true, false, true, false, false,
  false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false,
  false, true, false, false, false, true, false, false, false, true, false, false, false, true, false, false,
  false, true, false, false, true]

theorem start : steps 5477 init = some (Sample (app T0 blank)) :=
  blank_reaches trans (n := 5477) (q := .A) (c := ⟨[], T0, .D⟩) (by decide +kernel)

/-- **The run from blank tape never halts if every sample point from step 5,477 on is the start of a proved sweep.** -/
theorem never_halts_of_cov (h : ∀ t R, 5477 ≤ t → steps t init = some (Sample R) → R 0 = true → Cov R) :
    ¬ HaltsFromBlank := by
  have key : ∀ n, ∃ t R, n ≤ t ∧ 5477 ≤ t ∧ steps t init = some (Sample R) ∧ R 0 = true := by
    intro n
    induction n with
    | zero => exact ⟨5477, _, by omega, Nat.le_refl _, start, rfl⟩
    | succ n ih =>
      obtain ⟨t, R, h1, h2, h3, h4⟩ := ih
      obtain ⟨R', h5, t', h6⟩ := next (h t R h2 h3 h4)
      exact ⟨t + (t' + 1), R', by omega, by omega, steps_seq trans h3 h6, h5⟩
  apply not_halts_of_forall
  intro n
  obtain ⟨t, R, h1, -, h3, -⟩ := key n
  obtain ⟨c', hc'⟩ := steps_le trans (show steps (n + (t - n)) init = some (Sample R) by
    rw [show n + (t - n) = t by omega]; exact h3)
  exact ⟨c', hc'⟩

end H144992

#print axioms H144992.never_halts_of_cov

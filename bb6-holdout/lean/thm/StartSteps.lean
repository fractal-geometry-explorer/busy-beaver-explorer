import PrefixBase
import BB6.Sweep
import BB6.Starts

/-!
# No halt in the first 10²⁹ steps, for the three machines on this table

The table `trans` from blank tape in the states A, B and C (the machines `m2` and `m1` of `BB6/Starts.lean` are the
starts B and C) reaches a clean tape of width 512 to 520 after 140 rounds (checked by the kernel).  From there `sweepAll` (`BB6/Sweep.lean`)
shows that every clean tape below a width H leads to a wider one at most J cells wider, and `hop_chain`
(`BB6/HopSteps.lean`) counts the steps: the run gets to a clean tape of width at least H, not before step (H³ − 512³)/(8 J) or so,
and does not halt on the way.

* `start_no_halt_kernel`: H = 2¹⁸, J = 300, evaluated by Lean's kernel: no halt in the first 7·10¹² steps.
* `start_no_halt`: H = 2³⁶, J = 400, by `native_decide` (it trusts the compiler as well): no halt in the first 10²⁹ steps.
* `thm/StartStepsFar.lean` takes H = 2⁴⁵: no halt in the first 5 · 10³⁶ steps.
-/

namespace BB6
open BB6.Sym

/-- The clean tape of width 512 (start B), 516 (start C) or 520 (start A). -/
def firstWidth : St → Nat
  | .B => 512
  | .C => 516
  | _ => 520

theorem reach_firstWidth {s : St} (hs : s = .A ∨ s = .B ∨ s = .C) :
    ∃ k, steps k ⟨blank, blank, s⟩ = some (roundStart [⟨.M, firstWidth s - 2⟩] (firstWidth s)) := by
  have key : ∀ {a n : Nat} {ms : List Mark} {W V : Nat}, steps a ⟨blank, blank, s⟩ = some (roundStart ms W) → roundWF ms W →
      roundsZ 1000 n ms W = .newRound [⟨.M, V - 2⟩] V →
      ∃ k, steps k ⟨blank, blank, s⟩ = some (roundStart [⟨.M, V - 2⟩] V) := by
    intro a n ms W V ha hwf hr
    obtain ⟨k, hk, -⟩ := rounds_run 1000 n ms W hwf (by rw [hr]; intro h; cases h)
    rw [hr] at hk
    exact ⟨a + k, steps_seq ha hk⟩
  rcases hs with rfl | rfl | rfl
  · exact key (n := 140) first_round_start first_round_start_wf (PR'.isRound_eq (by decide +kernel))
  · exact key (n := 140) first_round_start_B (roundWF_one (W := 8).mpr (by decide)) (PR'.isRound_eq (by decide +kernel))
  · exact key (n := 140) first_round_start_C (roundWF_one (W := 6).mpr (by decide)) (PR'.isRound_eq (by decide +kernel))

/-- **No halt before the tape is H cells wide**, with a lower bound N on the steps that takes: from blank tape in the states A, B and
C, if the sweep over the widths 512 to H succeeds with hops of at most J cells. -/
theorem start_no_halt_of {J H par d N : Nat} (h : sweepAll J 512 H par d = true) (hJ : 10 + J ≤ 512)
    (hN : 520 ^ 3 + 8 * J * N < (H - 9 - J) ^ 3) {s : St} (hs : s = .A ∨ s = .B ∨ s = .C) :
    steps N ⟨blank, blank, s⟩ ≠ none := by
  intro hT
  obtain ⟨a, ha⟩ := reach_firstWidth hs
  have hw : firstWidth s % 2 = 0 ∧ 512 ≤ firstWidth s ∧ firstWidth s ≤ 520 := by rcases hs with rfl | rfl | rfl <;> decide
  obtain ⟨k, W', h1, -, -, h2, h3⟩ := hop_chain hJ (sweepAll_sound (by decide) h) _ _ (Nat.le_refl _) hw.1 hw.2.1
  obtain ⟨hle, -⟩ := steps_none_split hT (steps_seq ha h2)
  have h4 : (H - 9 - J) ^ 3 ≤ (W' - 9 - J) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h5 : (firstWidth s - 9 - J) ^ 3 ≤ 520 ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have h6 : 8 * J * k ≤ 8 * J * N := Nat.mul_le_mul_left _ (by omega)
  omega

/-- The same for the machine `m1`, `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE`. -/
theorem m1_no_halt_of {N : Nat} (h : steps N ⟨blank, blank, .C⟩ ≠ none) : stepsT m1 N ⟨blank, blank, .A⟩ ≠ none :=
  fun hT => h ((m1_halts_iff N).mp hT)

/-- The same for the machine `m2`, `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---`, which takes at least as many steps. -/
theorem m2_no_halt_of {N : Nat} (h : steps N ⟨blank, blank, .B⟩ ≠ none) : stepsT m2 N ⟨blank, blank, .A⟩ ≠ none :=
  fun hT => h (halts_of_m2 N (.inl ⟨by simp, (flip_blank _ _).symm, by simp⟩) hT)

theorem sweep_kernel : sweepAll 300 512 (2 ^ 18) 0 16 = true := by decide +kernel

/-- **No halt in the first 7·10¹² steps** from blank tape in the states A, B and C, checked by Lean's kernel alone. -/
theorem start_no_halt_kernel {s : St} (hs : s = .A ∨ s = .B ∨ s = .C) : steps 7000000000000 ⟨blank, blank, s⟩ ≠ none :=
  start_no_halt_of sweep_kernel (by decide) (by decide) hs

theorem m1_no_halt_kernel : stepsT m1 7000000000000 ⟨blank, blank, .A⟩ ≠ none :=
  m1_no_halt_of (start_no_halt_kernel (.inr (.inr rfl)))

theorem m2_no_halt_kernel : stepsT m2 7000000000000 ⟨blank, blank, .A⟩ ≠ none :=
  m2_no_halt_of (start_no_halt_kernel (.inr (.inl rfl)))

theorem sweep_36 : sweepAll 400 512 (2 ^ 36) 6 32 = true := by native_decide

/-- **No halt in the first 10²⁹ steps** from blank tape in the states A, B and C. -/
theorem start_no_halt {s : St} (hs : s = .A ∨ s = .B ∨ s = .C) : steps (10 ^ 29) ⟨blank, blank, s⟩ ≠ none :=
  start_no_halt_of sweep_36 (by decide) (by decide) hs

theorem m1_no_halt : stepsT m1 (10 ^ 29) ⟨blank, blank, .A⟩ ≠ none := m1_no_halt_of (start_no_halt (.inr (.inr rfl)))

theorem m2_no_halt : stepsT m2 (10 ^ 29) ⟨blank, blank, .A⟩ ≠ none := m2_no_halt_of (start_no_halt (.inr (.inl rfl)))

#print axioms m1_no_halt_kernel
#print axioms m2_no_halt_kernel
#print axioms m1_no_halt
#print axioms m2_no_halt

end BB6

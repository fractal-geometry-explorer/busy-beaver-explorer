import CleanTheorem
import PrefixBase
import BB6.Starts
import BB6.HaltStretch

/-!
# What a halt of the two other starts needs

The machines `m1` and `m2` of `BB6/Starts.lean` run this folder's table from blank tape in the states C and B.  The
clean-tape tree (`clean_tree_step_G`, `thm/CleanTheorem.lean`) speaks of every clean tape, whatever start it comes from, so it holds for
their runs too.  `m1_halt_clean` and `m2_halt_clean`: if the machine halts from blank tape, its run first reaches a clean tape of
width W ≥ 65,540 with W/2 in a cut class of the tree at every depth, and halts from there.  In the residues mod 6 the three machines
share nothing: W ≡ 0 for `m1`, 2 for `m2` and 4 for the table started in state A.

The runs to the first clean tapes past 2¹⁶ are checked by the kernel; the checkpoints come from `PrefixGen.lean` (start widths 6
and 8).
-/

namespace BB6
open BB6.Sym

theorem pfxC0 : (roundsZ 1000 5000 [⟨.M, 4⟩] 6).isRound
    [⟨.M, 17860⟩] 17862 = true := by decide +kernel
theorem pfxC1 : (roundsZ 1000 5000 [⟨.M, 17860⟩] 17862).isRound
    [⟨.M, 2230⟩, ⟨.W, 18964⟩] 35695 = true := by decide +kernel
theorem pfxC2 : (roundsZ 1000 5000 [⟨.M, 2230⟩, ⟨.W, 18964⟩] 35695).isRound
    [⟨.M, 13384⟩, ⟨.W, 33466⟩] 53545 = true := by decide +kernel
theorem pfxC3 : (roundsZ 1000 3367 [⟨.M, 13384⟩, ⟨.W, 33466⟩] 53545).isRound
    [⟨.M, 65542⟩] 65544 = true := by decide +kernel

/-- From blank tape in state C, the clean tape of width 65544. -/
theorem prefix_C : ∃ k, steps k ⟨blank, blank, .C⟩ = some (roundStart [⟨.M, 65544 - 2⟩] 65544) := by
  have h := PR'.isRound_eq pfxC0
  have h := roundsZ_chain h (PR'.isRound_eq pfxC1)
  have h := roundsZ_chain h (PR'.isRound_eq pfxC2)
  have h := roundsZ_chain h (PR'.isRound_eq pfxC3)
  obtain ⟨k, hk, -⟩ := rounds_run 1000 _ [⟨.M, 4⟩] 6 (roundWF_one (W := 6).mpr (by decide)) (by rw [h]; intro h; cases h)
  rw [h] at hk
  exact ⟨14 + k, steps_seq first_round_start_C hk⟩

theorem pfxB0 : (roundsZ 1000 5000 [⟨.M, 6⟩] 8).isRound
    [⟨.M, 8916⟩, ⟨.M, 17837⟩] 17839 = true := by decide +kernel
theorem pfxB1 : (roundsZ 1000 5000 [⟨.M, 8916⟩, ⟨.M, 17837⟩] 17839).isRound
    [⟨.M, 8916⟩, ⟨.W, 22296⟩] 35673 = true := by decide +kernel
theorem pfxB2 : (roundsZ 1000 5000 [⟨.M, 8916⟩, ⟨.W, 22296⟩] 35673).isRound
    [⟨.M, 14210⟩, ⟨.M, 27581⟩, ⟨.W, 40541⟩] 53498 = true := by decide +kernel
theorem pfxB3 : (roundsZ 1000 3378 [⟨.M, 14210⟩, ⟨.M, 27581⟩, ⟨.W, 40541⟩] 53498).isRound
    [⟨.M, 65538⟩] 65540 = true := by decide +kernel

/-- From blank tape in state B, the clean tape of width 65540. -/
theorem prefix_B : ∃ k, steps k ⟨blank, blank, .B⟩ = some (roundStart [⟨.M, 65540 - 2⟩] 65540) := by
  have h := PR'.isRound_eq pfxB0
  have h := roundsZ_chain h (PR'.isRound_eq pfxB1)
  have h := roundsZ_chain h (PR'.isRound_eq pfxB2)
  have h := roundsZ_chain h (PR'.isRound_eq pfxB3)
  obtain ⟨k, hk, -⟩ := rounds_run 1000 _ [⟨.M, 6⟩] 8 (roundWF_one (W := 8).mpr (by decide)) (by rw [h]; intro h; cases h)
  rw [h] at hk
  exact ⟨25 + k, steps_seq first_round_start_B hk⟩

theorem noG_end (W : Nat) : noG [⟨.M, W⟩] := by
  intro m hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  subst hm; simp

/-- A halt from a clean tape of width at least Γ passes through a clean tape that is cut at every depth. -/
theorem clean_halt_cut (Γ : Nat) (hΓ : 6 ≤ Γ) (T : Nat) : ∀ (W : Nat), W % 2 = 0 → Γ ≤ W →
    steps T (roundStart [⟨.M, W - 2⟩] W) = none →
    ∃ W' k, W ≤ W' ∧ W' % 2 = 0 ∧ (∀ d, (cleanTreeG Γ d).cutMem [(W' : Int) / 2, 0] = true) ∧
      steps k (roundStart [⟨.M, W - 2⟩] W) = some (roundStart [⟨.M, W' - 2⟩] W') ∧
      steps (T - k) (roundStart [⟨.M, W' - 2⟩] W') = none := by
  induction T using Nat.strongRecOn with
  | ind T ih =>
    intro W hW hA hT
    by_cases hstop : ∀ d, (cleanTreeG Γ d).cutMem [(W : Int) / 2, 0] = true
    · exact ⟨W, 0, Nat.le_refl _, hW, hstop, rfl, by simpa using hT⟩
    obtain ⟨d, hd⟩ := Classical.not_forall.mp hstop
    obtain ⟨n, k, ms', W', hr, hk, hc⟩ := clean_tree_step_G Γ d W hΓ hW hA
    rcases hc with hc | ⟨-, rfl, hlt⟩
    · exact absurd hc hd
    have hG6 : 6 ≤ W := by omega
    obtain ⟨-, -, hwf'⟩ := rounds_run 1000 n _ _ (roundWF_one.mpr ⟨hG6, hW⟩) (by rw [hr]; intro h; cases h)
    rw [hr] at hwf'
    have hW' : 6 ≤ W' ∧ W' % 2 = 0 := roundWF_one.mp hwf'
    obtain ⟨hle, hT'⟩ := steps_none_split hT hk
    have hk1 : k ≠ 0 := by
      rintro rfl
      simp only [steps, Option.some.injEq] at hk
      exact roundStart_one_ne W W' hG6 hlt hW hW'.2 hk
    obtain ⟨W'', k'', h1, h2, h3, h4, h5⟩ := ih (T - k) (by omega) W' hW'.2 (by omega) hT'
    exact ⟨W'', k + k'', by omega, h2, h3, steps_seq hk h4, by rw [Nat.sub_add_eq]; exact h5⟩

/-- The same from blank tape in any state whose run reaches a clean tape of even width W₀ ≥ Γ; the mark model, run from the
cut clean tape, reaches a close at the right end or an interior contact. -/
theorem start_halt_clean {s : St} (Γ W₀ : Nat) (hΓ : 6 ≤ Γ) (hW₀ : W₀ % 2 = 0) (hle₀ : Γ ≤ W₀)
    (hp : ∃ k, steps k ⟨blank, blank, s⟩ = some (roundStart [⟨.M, W₀ - 2⟩] W₀)) (T : Nat)
    (hT : steps T ⟨blank, blank, s⟩ = none) :
    ∃ W k, W₀ ≤ W ∧ W % 2 = 0 ∧ (∀ d, (cleanTreeG Γ d).cutMem [(W : Int) / 2, 0] = true) ∧
      steps k ⟨blank, blank, s⟩ = some (roundStart [⟨.M, W - 2⟩] W) ∧
      steps (T - k) (roundStart [⟨.M, W - 2⟩] W) = none ∧
      ∃ t, Reach ⟨[], 1, [⟨.M, W - 2⟩], W⟩ t ∧ t.wf ∧ (EndClose t ∨ InteriorContact t) := by
  obtain ⟨k₀, hk₀⟩ := hp
  obtain ⟨-, hT₀⟩ := steps_none_split hT hk₀
  obtain ⟨W, k, hle, hW, hcut, hk, hTW⟩ := clean_halt_cut Γ hΓ (T - k₀) W₀ hW₀ hle₀ hT₀
  obtain ⟨t, ht, htw, hts⟩ := round_halt_needs_contact [⟨.M, W - 2⟩] W _ (roundWF_one.mpr ⟨by omega, hW⟩) (noG_end _) hTW
  exact ⟨W, k₀ + k, hle, hW, hcut, steps_seq hk₀ hk, by rw [Nat.sub_add_eq]; exact hTW, t, ht, htw, stuck_cases hts⟩

/-- **What a halt of `1RB1RD_1LC0LE_1RA0LB_1RB---_0LF0RC_0RA1LE` needs**: a clean tape of width W ≥ 65,544, W ≡ 0 (mod 6), on its
way (in the mirror, as the table `trans` started in state C) with W/2 in a cut class at every depth, from which it halts. -/
theorem m1_halt_clean (T : Nat) (hT : stepsT m1 T ⟨blank, blank, .A⟩ = none) :
    ∃ W k : Nat, 65544 ≤ W ∧ W % 6 = 0 ∧ (∀ d, (cleanTreeG 65536 d).cutMem [(W : Int) / 2, 0] = true) ∧
      steps k ⟨blank, blank, .C⟩ = some (roundStart [⟨.M, W - 2⟩] W) ∧
      steps (T - k) (roundStart [⟨.M, W - 2⟩] W) = none ∧
      ∃ t, Reach ⟨[], 1, [⟨.M, W - 2⟩], W⟩ t ∧ t.wf ∧ (EndClose t ∨ InteriorContact t) := by
  obtain ⟨W, k, h1, h2, h3, h4, h5⟩ :=
    start_halt_clean 65536 65544 (by decide) (by decide) (by decide) prefix_C T ((m1_halts_iff T).mp hT)
  exact ⟨W, k, h1, (start_clean_mod6 h4 (by omega) h2).1 rfl, h3, h4, h5⟩

/-- **What a halt of `1RB0LC_1RC0RF_1LA0LD_0LE0RA_0RB1LD_0LA---` needs**: the same with the start state B, W ≥ 65,540 and
W ≡ 2 (mod 6). -/
theorem m2_halt_clean (m : Nat) (hm : stepsT m2 m ⟨blank, blank, .A⟩ = none) :
    ∃ T W k : Nat, 65540 ≤ W ∧ W % 6 = 2 ∧ (∀ d, (cleanTreeG 65536 d).cutMem [(W : Int) / 2, 0] = true) ∧
      steps k ⟨blank, blank, .B⟩ = some (roundStart [⟨.M, W - 2⟩] W) ∧
      steps (T - k) (roundStart [⟨.M, W - 2⟩] W) = none ∧
      ∃ t, Reach ⟨[], 1, [⟨.M, W - 2⟩], W⟩ t ∧ t.wf ∧ (EndClose t ∨ InteriorContact t) := by
  obtain ⟨T, hT⟩ := m2_halts_iff.mp ⟨m, hm⟩
  obtain ⟨W, k, h1, h2, h3, h4, h5⟩ :=
    start_halt_clean 65536 65540 (by decide) (by decide) (by decide) prefix_B T hT
  exact ⟨T, W, k, h1, (start_clean_mod6 h4 (by omega) h2).2 rfl, h3, h4, h5⟩

/-- **The open questions, reduced.**  If no clean tape of width W ≥ 65,536, W ≡ 0 (or 2) mod 6, with W/2 in a cut class at every
depth leads to a halt, then `m1` (or `m2`) never halts. -/
theorem m1_never_halts_of (h : ∀ W : Nat, 65536 ≤ W → W % 6 = 0 → (∀ d, (cleanTreeG 65536 d).cutMem [(W : Int) / 2, 0] = true) →
    ∀ T, steps T (roundStart [⟨.M, W - 2⟩] W) ≠ none) (T : Nat) : stepsT m1 T ⟨blank, blank, .A⟩ ≠ none := by
  intro hT
  obtain ⟨W, k, h1, h2, h3, -, h5, -⟩ := m1_halt_clean T hT
  exact h W (by omega) h2 h3 _ h5

theorem m2_never_halts_of (h : ∀ W : Nat, 65536 ≤ W → W % 6 = 2 → (∀ d, (cleanTreeG 65536 d).cutMem [(W : Int) / 2, 0] = true) →
    ∀ T, steps T (roundStart [⟨.M, W - 2⟩] W) ≠ none) (m : Nat) : stepsT m2 m ⟨blank, blank, .A⟩ ≠ none := by
  intro hm
  obtain ⟨T, W, k, h1, h2, h3, -, h5, -⟩ := m2_halt_clean m hm
  exact h W (by omega) h2 h3 _ h5

#print axioms m1_halt_clean
#print axioms m2_halt_clean

end BB6

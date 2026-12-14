import Walk

/-!
# The rebuild, from one V = 0 moment to the next

`mcfg N m` is the moment V = 0 of a phase: the up-counter N on the left of the gap `00`, header `0110101`, the
down-counter of m zero digits.  A rebuild starts there.  `rbW` is the closed map's walk on N: an even N ends the
rebuild at once (i = 0, δ = 4); for an odd N = 1 R the first step adds one to R (one digit wider, so a carry out of
the top is kept) and `walk` reads the pairs of that sum.  `rebuild_complete` shows that the machine follows the walk
whenever it stops inside N and 2 i + 2 ≤ |N| ≤ m + 1, ending at the next V = 0 moment with m + 5 i + 3 digits.
-/

set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

namespace H163594
open TM

local notation "rf" => List.replicate

/-- The moment V = 0: up-counter X, header `0110101`, a down-counter of m zero digits, blank tape beyond. -/
def mcfg (X : List Bool) (m : Nat) : Config := tcfg hdr0 X (rf m false) blank (cons true blank)

/-- The closed map's walk on the up-counter N: (i, δ) with j = 2 i + 1 digits read and the new deficit δ. -/
def rbW : List Bool → Option (Nat × Nat)
  | false :: _ => some (0, 4)
  | true :: R => walk (pairsOf (inc (R ++ [false]))) 0 0 0
  | [] => none

theorem encU_zeros_blank (k : Nat) : encU (rf k false) blank = blank := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, encU, ih]
    simp only [dU, app, cons_false_blank]

theorem encU_pad (X : List Bool) (k : Nat) : encU (X ++ rf k false) blank = encU X blank := by
  rw [encU_append, encU_zeros_blank]

theorem val_pad (X : List Bool) (k : Nat) : val (X ++ rf k false) = val X := by
  rw [val_append, val_replicate_false]; simp

/-- The end of a rebuild: the phase runs V down to zero. -/
theorem finish (Xd z : List Bool) (hL : Xd.length ≤ z.length) :
    ∃ u, Reach (CE Xd blank z (cons true blank)) (mcfg u z.length) ∧ u.length = z.length + 1 ∧
      val u = val Xd + val z := by
  have h1 := val_lt Xd
  have h2 := val_lt z
  have h3 : 2 ^ Xd.length ≤ 2 ^ z.length := Nat.pow_le_pow_right (by decide) hL
  have hl0 : (Xd ++ rf (z.length + 1 - Xd.length) false).length = z.length + 1 := by simp; omega
  obtain ⟨u', s, hs, hl, hv⟩ := phase_to_zero hdr0 (Or.inl rfl) (Xd ++ rf (z.length + 1 - Xd.length) false) z blank
    (cons true blank) (by rw [val_pad, hl0, Nat.pow_succ]; omega)
  refine ⟨u', reach_congr (reach_of hs) ?_ rfl, by omega, by rw [hv, val_pad]⟩
  simp only [tcfg, CE, encU_pad, app]

theorem walk_first (s : Nat) (X : List Bool) (i δ : Nat)
    (hw : walk (pairsOf (rf s false ++ true :: X)) 0 0 0 = some (i, δ)) : s + 1 ≤ 2 * i := by
  obtain ⟨k, rfl | rfl⟩ : ∃ k, s = 2 * k ∨ s = 2 * k + 1 := ⟨s / 2, by omega⟩
  · rw [pairsOf_rf, walk_skip] at hw
    have := walk_ge _ _ _ _ _ _ hw; omega
  · rw [List.replicate_succ', List.append_assoc, List.singleton_append, pairsOf_rf, walk_skip] at hw
    have := walk_ge _ _ _ _ _ _ hw; omega

theorem drop_past (A B X : List Bool) (n : Nat) (hA : A.length = B.length) (h : A.length ≤ n) :
    (A ++ X).drop n = (B ++ X).drop n := by
  have e1 : A.drop n = [] := List.drop_eq_nil_of_le h
  have e2 : B.drop n = [] := List.drop_eq_nil_of_le (hA ▸ h)
  rw [List.drop_append, List.drop_append, e1, e2, hA]

/-- **Whenever the closed map's walk stops, the machine follows it.**  For
`1RB1LD_1RC0RB_1LA1RC_1LE0LA_1LF---_1LC---`: if the walk on N stops after i pairs with deficit δ, and
2 i + 2 ≤ |N| ≤ m + 1, the machine goes from the V = 0 moment (N, m) to the V = 0 moment (u, m + c), c = 5 i + 3, with
u = (N >> (2 i + 1)) + 2^(m + c) − δ written with m + c + 1 digits, so the bound |u| ≤ (m + c) + 1 holds again. -/
theorem rebuild_complete (N : List Bool) (m : Nat) (hm : 1 ≤ m) (i δ : Nat) (hw : rbW N = some (i, δ))
    (hL : N.length ≤ m + 1) (hi : 2 * i + 2 ≤ N.length) :
    ∃ u, Reach (mcfg N m) (mcfg u (m + 5 * i + 3)) ∧ u.length = m + 5 * i + 4 ∧
      val u + δ = val (N.drop (2 * i + 1)) + 2 ^ (m + 5 * i + 3) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rcases N with _ | ⟨b, R⟩
  · simp at hi
  cases b
  · -- N even: the rebuild ends at once
    simp only [rbW, Option.some.injEq, Prod.mk.injEq] at hw
    obtain ⟨rfl, rfl⟩ := hw
    have hS := step_start_0 n R blank blank
    rw [cons_false_blank] at hS
    have hz : (false :: false :: rf (n + 2) true).length = n + 1 + 5 * 0 + 3 := by simp
    obtain ⟨u, hR, hl, hv⟩ := finish R (false :: false :: rf (n + 2) true)
      (by simp only [List.length_cons, List.length_replicate] at hL ⊢; omega)
    refine ⟨u, (hS.trans ?_), by omega, ?_⟩
    · rw [hz] at hR
      exact reach_congr hR (by simp only [CE, app]) rfl
    · rw [hv]
      have hr := val_replicate_true (n + 2)
      simp only [val, List.drop_succ_cons, List.drop_zero, Nat.mul_zero, Nat.add_zero, Bool.toNat] at hr ⊢
      rw [show n + 1 + 0 + 3 = n + 2 + 2 by omega, pow_mul4]
      simp only [Bool.false_eq_true, ↓reduceIte] at *
      omega
  · -- N odd
    simp only [rbW] at hw
    obtain ⟨s, Xr, hsplit, hXr⟩ := lead_split true (R ++ [false])
    rcases hXr with rfl | ⟨X', rfl⟩
    · exfalso
      have : false ∈ R ++ [false] := by simp
      rw [hsplit, List.append_nil, List.mem_replicate] at this
      exact absurd this.2 (by decide)
    simp only [Bool.not_true] at hsplit
    have hinc : inc (R ++ [false]) = rf s false ++ true :: X' := by rw [hsplit, inc_rt, inc_false]
    rw [hinc] at hw
    have hj := walk_first s X' i δ hw
    have hS := step_start_1 n s X' blank blank
    rw [cons_false_blank] at hS
    have hlenX : (rf s false ++ true :: X').length = R.length + 1 := by
      rw [← hinc, length_inc]; simp
    obtain ⟨z0, hz0l, hz0v, hT⟩ := tick_step hdr1 (Or.inr rfl) [false, false, false]
      (encU (rf s false ++ true :: X') blank) (rf (n + 2) true) (cons true blank)
      (by have := val_replicate_true (n + 2); have := pow_two_pos (n + 1); rw [Nat.pow_succ] at *; omega)
    have hrt := val_replicate_true (n + 2)
    simp only [List.length_replicate] at hz0l
    have hb : 0 + 2 + 2 ^ (2 * (i - 0)) ≤ 2 ^ z0.length := by
      rw [hz0l, Nat.sub_zero]
      have : 2 ^ (2 * i) * 4 ≤ 2 ^ (n + 2) := by
        rw [← pow_mul4]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have := pow_two_pos (2 * i); omega
    obtain ⟨z, hR, hzl, hzv⟩ := loop blank (cons true blank) _ (rf s false ++ true :: X') z0 0 0 i δ (Nat.le_refl _)
      (by rw [hz0l]; omega) hw hb (by rw [hlenX, Nat.sub_zero]; simp only [List.length_cons] at hi; omega)
    rw [Nat.sub_zero] at hR hzl
    -- the digits above the pairs read are those of N
    have hdrop : (rf s false ++ true :: X').drop (2 * i) = R.drop (2 * i) ++ [false] := by
      rw [← List.singleton_append, ← List.append_assoc, drop_past _ (rf s true ++ [false]) _ _ (by simp) (by simp; omega),
        List.append_assoc, List.singleton_append, ← hsplit, List.drop_append_of_le_length (by simp at hi; omega)]
    rw [hdrop] at hR
    obtain ⟨u, hR2, hl, hv⟩ := finish (R.drop (2 * i) ++ [false]) z (by simp at hL ⊢; omega)
    have hzl' : z.length = n + 1 + 5 * i + 3 := by omega
    have hlast : Reach (CE (R.drop (2 * i) ++ [false]) blank z (cons true blank)) (mcfg u (n + 1 + 5 * i + 3)) := by
      rw [hzl'] at hR2; exact hR2
    have h0 : mcfg (true :: R) (n + 1) = ⟨cons false (cons false (encU (true :: (rf s true ++ false :: X')) blank)),
        app hdr0 (encV (rf (n + 1) false) (cons true blank)), .E⟩ := by
      rw [← hsplit, show true :: (R ++ [false]) = (true :: R) ++ rf 1 false from rfl, encU_pad]; rfl
    refine ⟨u, (reach_congr hS h0.symm rfl).trans ((reach_congr hT rfl rfl).trans (hR.trans hlast)), by omega, ?_⟩
    · rw [hv, List.drop_succ_cons, ← hzl', ← hzv, show val (R.drop (2 * i) ++ [false]) = val (R.drop (2 * i)) by
        rw [show [false] = rf 1 false from rfl, val_pad]]
      omega

end H163594

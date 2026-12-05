import TailEnd

/-!
# A carry into the big levels and the tape end

The levels behind the front are *big* (`BigL`: `a + b - b % 2 ≥ 8`, or the group `11 11 11 11 (100)^m` with `m ≥ 6`)
and the tape ends in one of 32 fixed words `tl i` (`TailEnd.lean`).  `deep`: a carry entering such a level list in
state `A` comes back as a signal (`Strong`) in front of big finished levels and again one of the 32 tape ends.  So the
set "big levels, then one of the 32 tape ends" is closed under carries, however many levels there are.
-/

namespace H112769
set_option linter.unusedSimpArgs false
open TM

theorem tl_head (j : Nat) (hj : j < 32) : ∃ T, tl j = cons true T := by
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _
  | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ | 25, _ | 26, _ | 27, _ | 28, _
  | 29, _ | 30, _ | 31, _ => exact ⟨_, rfl⟩
  | _ + 32, h => exact absurd h (by omega)

theorem good_of_strong (σ : Sig) (Fs : List (Nat × Nat)) (j : Nat) (hj : j < 32) (h : Strong σ) :
    Good (σ, Fs) (tl j) := by
  cases σ with
  | C =>
    cases Fs with
    | nil => exact tl_head j hj
    | cons f Fs => exact encs_head f Fs _
  | Bv n => simp only [Strong] at h; simp only [Good]; omega
  | Bz n => simp only [Strong] at h; simp only [Good]; omega

/-- A left step over a big crossed level keeps the signal strong and the finished levels big. -/
theorem big_lstep (b : Bool) (c : Nat) (hc : 2 ≤ c) (σ : Sig) (Fs : List (Nat × Nat)) (hs : Strong σ) (hF : BigL Fs) :
    Strong (lstep (b, c) (σ, Fs)).1 ∧ BigL (lstep (b, c) (σ, Fs)).2 := by
  cases b <;> cases σ with
  | C => exact ⟨by simp only [lstep, Strong]; omega, hF⟩
  | Bv n =>
    simp only [Strong] at hs
    first
    | (obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
       exact ⟨by simp only [lstep, Strong]; omega, BigL.lv (by unfold BigLv; omega) hF⟩)
    | exact ⟨trivial, BigL.lv (by unfold BigLv; omega) (BigL.lv (by unfold BigLv; omega) hF)⟩
  | Bz n =>
    simp only [Strong] at hs
    first
    | (obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
       exact ⟨by simp only [lstep, Strong]; omega, BigL.lv (by unfold BigLv; omega) hF⟩)
    | (obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
       exact ⟨trivial, BigL.lv (by unfold BigLv; omega) (BigL.q (by omega) hF)⟩)

/-- A left step over a crossed level with a strong signal never comes back as `C` without a finished level. -/
theorem lstep_C (b : Bool) (c : Nat) (σ : Sig) (Fs : List (Nat × Nat)) (hs : Strong σ) :
    (lstep (b, c) (σ, Fs)).2 = [] → (lstep (b, c) (σ, Fs)).1 = .C → False := by
  intro h1 h2
  cases b <;> cases σ with
  | C => simp only [lstep] at h2; exact Sig.noConfusion h2
  | Bv n =>
    simp only [Strong] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [lstep] at h1 h2
    first | exact Sig.noConfusion h2 | exact absurd h1 (List.cons_ne_nil _ _)
  | Bz n =>
    simp only [Strong] at hs
    first
    | (obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
       simp only [lstep] at h1 h2; exact Sig.noConfusion h2)
    | (obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
       simp only [lstep] at h1 h2; exact absurd h1 (List.cons_ne_nil _ _))

/-- The carry into big levels in front of one of the 32 tape ends. -/
theorem deep (Ls : List (Nat × Nat)) (hL : BigL Ls) (hne : Ls ≠ []) (i : Nat) (hi : i < 32) (X : Tape) :
    ∃ (σ : Sig) (Fs : List (Nat × Nat)) (j : Nat), j < 32 ∧ Strong σ ∧ BigL Fs ∧ (Fs = [] → σ = .C → CEnd j) ∧
      ∃ k, steps k ⟨X, encs Ls (tl i), .A⟩ = some ⟨X, σ.tape (encs Fs (tl j)), σ.st⟩ := by
  induction hL generalizing X with
  | nil => exact absurd rfl hne
  | @lv a b L hab hL ih =>
    unfold BigLv at hab
    rcases Nat.lt_or_ge b 2 with hb | hb
    · -- crossed: a ≥ 8
      obtain ⟨c, rfl⟩ : ∃ c, a = c + 8 := ⟨a - 8, by omega⟩
      have hz : ∃ z : Bool × Nat, zlev z = (c + 8, b) ∧ 2 ≤ z.2 := by
        match b, hb with
        | 0, _ => exact ⟨(false, c + 2), rfl, by simp⟩
        | 1, _ => exact ⟨(true, c + 2), rfl, by simp⟩
      obtain ⟨⟨zb, zc⟩, hz, hzc⟩ := hz
      cases L with
      | nil =>
        obtain ⟨σ, Fs, j, hj, hs, hF, hc, h⟩ := tail_step i hi zb zc hzc
        obtain ⟨k, hk⟩ := h X
        rw [hz] at hk
        exact ⟨σ, Fs, j, hj, hs, hF, hc, k, hk⟩
      | cons l L =>
        obtain ⟨σ, Fs, j, hj, hs, hF, -, k₂, h₂⟩ := ih (by simp) (Zl (zb, zc) X)
        obtain ⟨k₁, h₁⟩ := rpass (zb, zc) X (encs (l :: L) (tl i))
        obtain ⟨k₃, h₃⟩ := lpass (zb, zc) (σ, Fs) X (tl j) (good_of_strong σ Fs j hj hs)
        obtain ⟨hs', hF'⟩ := big_lstep zb zc hzc σ Fs hs hF
        refine ⟨_, _, j, hj, hs', hF', fun h1 h2 => (lstep_C zb zc σ Fs hs h1 h2).elim, k₁ + (k₂ + k₃), ?_⟩
        rw [hz] at h₁
        exact steps_seq trans h₁ (steps_seq trans h₂ h₃)
    · -- tick
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
      cases a with
      | zero =>
        refine ⟨.C, (2, b) :: L, i, hi, trivial, BigL.lv (by unfold BigLv; omega) hL, fun h => absurd h (List.cons_ne_nil _ _), 24, ?_⟩
        exact tickO b X (encs L (tl i))
      | succ a =>
        refine ⟨.C, (a + 3, b) :: L, i, hi, trivial, BigL.lv (by unfold BigLv; omega) hL, fun h => absurd h (List.cons_ne_nil _ _), 16 * a + 40, ?_⟩
        exact tickG a b X (encs L (tl i))
  | @q m L hm hL ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 4 := ⟨m - 4, by omega⟩
    refine ⟨.C, (6, m) :: L, i, hi, trivial, BigL.lv (by unfold BigLv; omega) hL, fun h => absurd h (List.cons_ne_nil _ _), 116, ?_⟩
    exact tickQ m X (encs L (tl i))

end H112769

import FrontRules
import Deep
import Start

/-!
# A clean phase end, with the carry into all the levels behind the front

A phase on the front `(110)^(x+2) 11100 (100)^r` (r = 0, 1, 2 left over) ends like this: the head passes the counter and
the front (`pass`, from `pre0` ... `pre2` of `FrontRules.lean`) and enters the first level L1 in state `A`; the carry
runs into L1 and the levels behind it (`deep`); the head comes back with a signal and the front finishes (`finish`,
from the nine `post` runs): the counter gains 2, or the y ≡ 1 regime starts (`cfgOne`), and a level that did not absorb
the carry is finished as `(2, n)` or `(6, n + 1)` (`finL`).

`DeepT T`: the tape behind the front is big levels followed by one of the 32 tape ends (`Deep.lean`); if there is no
big level at all, the tape end is one of three (`Bare`), which the carry runs into directly (`bare27`, `bare28`,
`bare30`).  `nEnd`: every clean phase end keeps `DeepT`.
-/

namespace H112769
set_option linter.unusedSimpArgs false
open TM

/-- The left tape after the front's pass. -/
def preL (r p x : Nat) : Tape :=
  match r with
  | 0 => preL0 p x
  | 1 => preL1 p x
  | _ => preL2 p x

theorem pass (r : Nat) (hr : r ≤ 2) (p x : Nat) (R : Tape) :
    ∃ k, steps k (cfg p (lv (x + 2) r R)) = some ⟨preL r p x, R, .A⟩ := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · have h := pre0 p x R
    simp only [cfg, lv, preL, preL0, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
    exact ⟨_, h⟩
  · have h := pre1 p x R
    simp only [cfg, lv, preL, preL1, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
    exact ⟨_, h⟩
  · have h := pre2 p x R
    simp only [cfg, lv, preL, preL2, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
    exact ⟨_, h⟩

/-- The level the front finishes for a signal that did not absorb the carry. -/
def finL : Sig → List (Nat × Nat)
  | .Bv (n + 1) => [(2, n)]
  | .Bz (n + 6) => [(6, n + 1)]
  | _ => []

/-- The configuration after a clean phase end with `r` left over and signal `σ` from L1. -/
def nres (r p x : Nat) (σ : Sig) (T : Tape) : Config :=
  match r, σ with
  | 0, .C => cfg (p + 2) (lv 0 (x + 2) T)
  | 0, _ => cfgOne p (x + 2) T
  | 1, .C => cfgOne p (x + 4) T
  | 1, _ => cfg (p + 2) (lv 0 (x + 2) T)
  | _, _ => cfg (p + 2) (lv 0 (x + 4) T)

theorem finish (r : Nat) (hr : r ≤ 2) (p x : Nat) (σ : Sig) (F : Tape) (hg : Good (σ, []) F) :
    ∃ k, steps k ⟨preL r p x, σ.tape F, σ.st⟩ = some (nres r p x σ (encs (finL σ) F)) := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · cases σ with
    | C =>
      obtain ⟨T, hT⟩ := hg
      simp only [encs] at hT
      subst hT
      have h := post0C p x T
      simp only [cfg, cfgOne, lv, preL, preL0, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
    | Bv n =>
      simp only [Good] at hg
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := post0Bv m p x F
      simp only [cfg, cfgOne, lv, preL, preL0, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
    | Bz n =>
      simp only [Good] at hg
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have h := post0Bz m p x F
      simp only [cfg, cfgOne, lv, preL, preL0, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
  · cases σ with
    | C =>
      obtain ⟨T, hT⟩ := hg
      simp only [encs] at hT
      subst hT
      have h := post1C p x T
      simp only [cfg, cfgOne, lv, preL, preL1, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
    | Bv n =>
      simp only [Good] at hg
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := post1Bv m p x F
      simp only [cfg, cfgOne, lv, preL, preL1, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
    | Bz n =>
      simp only [Good] at hg
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have h := post1Bz m p x F
      simp only [cfg, cfgOne, lv, preL, preL1, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
  · cases σ with
    | C =>
      obtain ⟨T, hT⟩ := hg
      simp only [encs] at hT
      subst hT
      have h := post2C p x T
      simp only [cfg, cfgOne, lv, preL, preL2, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
    | Bv n =>
      simp only [Good] at hg
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have h := post2Bv m p x F
      simp only [cfg, cfgOne, lv, preL, preL2, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩
    | Bz n =>
      simp only [Good] at hg
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have h := post2Bz m p x F
      simp only [cfg, cfgOne, lv, preL, preL2, nres, finL, encs, Sig.tape, Sig.st, enc, W, V, nf_succ, nf_app3, nf_zero, nf_W, nf_V, rot, rotV] at h ⊢
      exact ⟨_, h⟩

/-! The three tape ends a carry can run into with no big level before it. -/

/-- `CEnd` (27, 28: a carry comes back from them as `C` with no finished level) and 30 (`enc 6 1 (tl 7)`). -/
def Bare (i : Nat) : Prop := i = 27 ∨ i = 28 ∨ i = 30

theorem bare_of_cend (j : Nat) (h : CEnd j) : Bare j := by
  unfold CEnd at h; unfold Bare; omega

theorem t30_eq : encs [(6, 1)] (tl 7) = tl 30 := by
  simp only [encs, enc, tl, t7, t30, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero]

theorem eBare27 (X : Tape) : steps 76 ⟨X, tl 27, .A⟩ = some ⟨X, Sig.tape (.Bz 6) (tl 7), .B⟩ := by
  have h := bare27 X
  simp only [tl, t27, t7, Sig.tape, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero] at h ⊢
  exact h

theorem eBare28 (X : Tape) : steps 84 ⟨X, tl 28, .A⟩ = some ⟨X, Sig.tape (.Bz 7) (tl 7), .B⟩ := by
  have h := bare28 X
  simp only [tl, t28, t7, Sig.tape, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero] at h ⊢
  exact h

theorem eBare30 (X : Tape) : steps 172 ⟨X, tl 30, .A⟩ = some ⟨X, Sig.tape (.Bv 7) (tl 8), .B⟩ := by
  have h := bare30 X
  simp only [tl, t30, t8, Sig.tape, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero] at h ⊢
  exact h

/-- The tape behind the front: big levels, then one of the 32 tape ends, which is one of `Bare` if there is no big
level. -/
def DeepT (T : Tape) : Prop :=
  ∃ (Ls : List (Nat × Nat)) (i : Nat), T = encs Ls (tl i) ∧ BigL Ls ∧ i < 32 ∧ (Ls = [] → Bare i)

theorem encs_append (A B : List (Nat × Nat)) (R : Tape) : encs (A ++ B) R = encs A (encs B R) := by
  induction A with
  | nil => rfl
  | cons a A ih => obtain ⟨x, y⟩ := a; simp only [List.cons_append, encs, ih]

theorem big_finL (σ : Sig) (hs : Strong σ) (F : List (Nat × Nat)) (hF : BigL F) : BigL (finL σ ++ F) := by
  cases σ with
  | C => exact hF
  | Bv n =>
    simp only [Strong] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact BigL.lv (by unfold BigLv; omega) hF
  | Bz n =>
    simp only [Strong] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact BigL.lv (by unfold BigLv; omega) hF

theorem finL_nil (σ : Sig) (hs : Strong σ) (h : finL σ = []) : σ = .C := by
  cases σ with
  | C => rfl
  | Bv n =>
    simp only [Strong] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact absurd h (List.cons_ne_nil _ _)
  | Bz n =>
    simp only [Strong] at hs
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact absurd h (List.cons_ne_nil _ _)

theorem good_nil (σ : Sig) (Fs : List (Nat × Nat)) (R : Tape) (h : Good (σ, Fs) R) : Good (σ, []) (encs Fs R) := by
  cases σ <;> simpa only [Good, encs] using h

/-- **A clean phase end keeps the tape behind the front in `DeepT`**, whatever the carry does: L1 ticks, or any number
of levels are crossed, reset and borrowed, down to the end of the tape. -/
theorem nEnd (r : Nat) (hr : r ≤ 2) (p x : Nat) (T : Tape) (hT : DeepT T) :
    ∃ (σ : Sig) (T' : Tape), DeepT T' ∧ ∃ k, steps k (cfg p (lv (x + 2) r T)) = some (nres r p x σ T') := by
  obtain ⟨Ls, i, rfl, hL, hi, hb⟩ := hT
  obtain ⟨k₁, h₁⟩ := pass r hr p x (encs Ls (tl i))
  cases Ls with
  | nil =>
    rcases hb rfl with rfl | rfl | rfl
    · obtain ⟨k₃, h₃⟩ := finish r hr p x (.Bz 6) (tl 7) (by simp only [Good]; omega)
      refine ⟨.Bz 6, _, ⟨[], 30, ?_, BigL.nil, by decide, fun _ => by unfold Bare; omega⟩, _,
        steps_seq trans h₁ (steps_seq trans (eBare27 _) h₃)⟩
      exact t30_eq
    · obtain ⟨k₃, h₃⟩ := finish r hr p x (.Bz 7) (tl 7) (by simp only [Good]; omega)
      exact ⟨.Bz 7, _, ⟨[(6, 2)], 7, rfl, BigL.lv (by unfold BigLv; omega) BigL.nil, by decide,
        fun h => absurd h (List.cons_ne_nil _ _)⟩, _, steps_seq trans h₁ (steps_seq trans (eBare28 _) h₃)⟩
    · obtain ⟨k₃, h₃⟩ := finish r hr p x (.Bv 7) (tl 8) (by simp only [Good]; omega)
      exact ⟨.Bv 7, _, ⟨[(2, 6)], 8, rfl, BigL.lv (by unfold BigLv; omega) BigL.nil, by decide,
        fun h => absurd h (List.cons_ne_nil _ _)⟩, _, steps_seq trans h₁ (steps_seq trans (eBare30 _) h₃)⟩
  | cons l L =>
    obtain ⟨σ, Fs, j, hj, hs, hF, hc, k₂, h₂⟩ := deep (l :: L) hL (List.cons_ne_nil _ _) i hi (preL r p x)
    obtain ⟨k₃, h₃⟩ := finish r hr p x σ (encs Fs (tl j)) (good_nil σ Fs _ (good_of_strong σ Fs j hj hs))
    refine ⟨σ, _, ⟨finL σ ++ Fs, j, (encs_append _ _ _).symm, big_finL σ hs Fs hF, hj, fun h => ?_⟩, _,
      steps_seq trans h₁ (steps_seq trans h₂ h₃)⟩
    have h1 : finL σ = [] := (List.append_eq_nil_iff.mp h).1
    have h2 : Fs = [] := (List.append_eq_nil_iff.mp h).2
    exact bare_of_cend j (hc h2 (finL_nil σ hs h1))

/-- The clean configuration that blank tape reaches at step 58,429 (`start`) has its levels in `DeepT`: two big
levels `(12, 27)`, `(10, 4)` and tape end 0; so does the one at step 399,523 (`clean_chain`). -/
theorem R3_eq : R3 = encs [(10, 4)] (tl 0) := by
  simp only [R3, lv, encs, enc, tl, t0, W, V, app_cons, app_nil, nf_succ, nf_app3, nf_zero]

theorem start_deep : DeepT (lv 12 26 R3) := by
  refine ⟨[(12, 27), (10, 4)], 0, ?_, BigL.lv (by unfold BigLv; omega) (BigL.lv (by unfold BigLv; omega) BigL.nil),
    by decide, fun h => absurd h (List.cons_ne_nil _ _)⟩
  rw [R3_eq]
  simp only [lv, encs, enc, W, V, nf_succ, nf_app3, nf_zero]

theorem chain_deep : DeepT (lv 20 18 R3) := by
  refine ⟨[(20, 19), (10, 4)], 0, ?_, BigL.lv (by unfold BigLv; omega) (BigL.lv (by unfold BigLv; omega) BigL.nil),
    by decide, fun h => absurd h (List.cons_ne_nil _ _)⟩
  rw [R3_eq]
  simp only [lv, encs, enc, W, V, nf_succ, nf_app3, nf_zero]

/-- **A whole clean phase** on an empty front `y = 3(k + 1) + r`: `k + 1` sweeps, then the phase end with the carry
into everything behind the front.  The result is `N(p + 2, ·)` again, or the start of the `y ≡ 1` regime (`cfgOne`),
with the tape behind the front still in `DeepT`. -/
theorem nPhase (r : Nat) (hr : r ≤ 2) (p k : Nat) (T : Tape) (hT : DeepT T) :
    ∃ (σ : Sig) (T' : Tape), DeepT T' ∧
      ∃ n, steps n (cfg p (lv 0 (3 * (k + 1) + r) T)) = some (nres r p (4 * k + 2) σ T') := by
  obtain ⟨σ, T', hT', n, h₂⟩ := nEnd r hr p (4 * k + 2) T hT
  have h₁ := phase p 0 (k + 1) r T
  rw [show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega] at h₁
  exact ⟨σ, T', hT', _, steps_seq trans h₁ h₂⟩

end H112769

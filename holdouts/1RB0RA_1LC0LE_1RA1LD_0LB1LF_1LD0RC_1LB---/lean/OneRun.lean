import One

/-!
# The y ≡ 1 regime and the block phases, put together

`yStage`: from `cfg 0 (lv 0 q (twin X T))` (what `oneCounter` leaves) the front's phase ends against the twin levels,
the second bouncer runs down (`bnc`, by induction) and the copy stage `Cp 0 (2q + 4)` starts.

`deepF`: a carry into the first level `(a, b)` of the copy stage and everything behind it; it ticks that level or
crosses it, and the signal back says enough about the first level to keep the copy stage going (`CopyOut`).

`absorb1`, `absorbZ`, `absorbF`, `eEnd`: the phases of a block front.
-/

namespace H112769
set_option linter.unusedSimpArgs false
open TM

/-! ## The second bouncer -/

theorem dbl (a b c d : Nat) (T : Tape) :
    ∃ k, steps k (S2c (a + 8) (b + 2) (c + 2) (d + 18) T) = some (S2c (a + 4) (b + 8) (c + 20) d T) :=
  ⟨_, steps_seq trans (e_b21 (a + 4) b c (d + 10) T) (e_b12 (a + 2) (b + 2) (c + 8) d T)⟩

theorem lastb (b c d : Nat) (T : Tape) :
    ∃ k, steps k (S2c 4 (b + 2) (c + 2) (d + 18) T) = some (S2c 0 (b + 8) (c + 20) d T) :=
  ⟨_, steps_seq trans (e_b21 0 b c (d + 10) T) (e_b12z (b + 2) (c + 8) d T)⟩

theorem bnc (j : Nat) : ∀ (b c d : Nat) (T : Tape),
    ∃ k, steps k (S2c (4 * j + 4) (b + 2) (c + 2) (d + 18 * j + 18) T) =
      some (S2c 0 (b + 6 * j + 8) (c + 18 * j + 20) d T) := by
  induction j with
  | zero => intro b c d T; exact lastb b c d T
  | succ j ih =>
    intro b c d T
    obtain ⟨k1, h1⟩ := dbl (4 * j) b c (d + 18 * j + 18) T
    obtain ⟨k2, h2⟩ := ih (b + 6) (c + 18) d T
    rw [show 4 * j + 8 = 4 * (j + 1) + 4 by omega, show d + 18 * j + 18 + 18 = d + 18 * (j + 1) + 18 by omega,
      show 4 * j + 4 = 4 * j + 4 from rfl] at h1
    rw [show b + 6 + 2 = b + 8 by omega, show c + 18 + 2 = c + 20 by omega,
      show b + 6 + 6 * j + 8 = b + 6 * (j + 1) + 8 by omega, show c + 18 + 18 * j + 20 = c + 18 * (j + 1) + 20 by omega] at h2
    exact ⟨_, steps_seq trans h1 h2⟩

theorem yeR (r : Nat) (hr : r ≤ 2) (x X : Nat) (T : Tape) :
    ∃ k, steps k (cfg 0 (lv (x + 4) r (twin (X + 38) T))) =
      some (S2c (x + 4) (2 * r + 2) (6 * r + 10) (X + 34 - 6 * r) T) := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact ⟨_, e_ye0 X x T⟩
  · exact ⟨_, e_ye1 X x T⟩
  · exact ⟨_, e_ye2 X x T⟩

/-- **From the new front to the copy stage.** -/
theorem yStage (q Xt : Nat) (T : Tape) (hq : q % 2 = 1) (hX : 6 * q + 32 ≤ Xt) :
    ∃ k, steps k (cfg 0 (lv 0 q (twin Xt T))) = some (Cp 0 (2 * q + 4) (enc (6 * q + 14) (Xt - 6 * q - 8) T)) := by
  obtain ⟨X, rfl⟩ : ∃ X, Xt = X + 38 := ⟨Xt - 38, by omega⟩
  rcases Nat.lt_or_ge q 3 with hq3 | hq3
  · obtain rfl : q = 1 := by omega
    have h1 := e_ye1z X T
    have h2 := e_bend 2 14 (X + 8) T
    rw [show X + 8 + 20 = X + 28 by omega] at h2
    rw [show 6 * 1 + 14 = 20 by omega, show X + 38 - 6 * 1 - 8 = X + 8 + 16 by omega]
    exact ⟨_, steps_seq trans h1 h2⟩
  · obtain ⟨k, hk⟩ : ∃ k, q / 3 = k + 1 := ⟨q / 3 - 1, by omega⟩
    have hph := phase 0 0 (k + 1) (q % 3) (twin (X + 38) T)
    rw [show 3 * (k + 1) + q % 3 = q by omega, show 0 + 4 * (k + 1) = 4 * k + 4 by omega] at hph
    obtain ⟨k1, h1⟩ := yeR (q % 3) (by omega) (4 * k) X T
    obtain ⟨k2, h2⟩ := bnc k (2 * (q % 3)) (6 * (q % 3) + 8) (X + 34 - 6 * (q % 3) - 18 * k - 18) T
    rw [show 2 * (q % 3) + 2 = 2 * (q % 3) + 2 from rfl,
      show X + 34 - 6 * (q % 3) - 18 * k - 18 + 18 * k + 18 = X + 34 - 6 * (q % 3) by omega,
      show 6 * (q % 3) + 8 + 2 = 6 * (q % 3) + 10 by omega] at h2
    have h3 := e_bend (2 * (q % 3) + 6 * k + 6) (6 * (q % 3) + 8 + 18 * k + 18) (X - 6 * (q % 3) - 18 * k - 4) T
    rw [show 2 * (q % 3) + 6 * k + 6 + 2 = 2 * (q % 3) + 6 * k + 8 by omega,
      show 6 * (q % 3) + 8 + 18 * k + 18 + 2 = 6 * (q % 3) + 8 + 18 * k + 20 by omega,
      show X - 6 * (q % 3) - 18 * k - 4 + 20 = X + 34 - 6 * (q % 3) - 18 * k - 18 by omega,
      show 2 * (q % 3) + 6 * k + 6 + 4 = 2 * q + 4 by omega,
      show 6 * (q % 3) + 8 + 18 * k + 18 + 6 = 6 * q + 14 by omega,
      show X - 6 * (q % 3) - 18 * k - 4 + 16 = X + 38 - 6 * q - 8 by omega] at h3
    exact ⟨_, steps_seq trans hph (steps_seq trans h1 (steps_seq trans h2 h3))⟩

/-! ## The carry of the copy stage -/

/-- The tape ends that may follow the copy stage's first level directly. -/
def T4 (i : Nat) : Prop := i = 27 ∨ i = 28 ∨ i = 30 ∨ i = 31

/-- What a carry into the first level `(a, b)` brings back: with `C` the first finished level is that level ticked,
or (if it was crossed) a level at least as long; otherwise the signal is at least as long as the level, and if no
level is finished the tape end is one the front can meet (`Bare`). -/
def CopyOut (a b : Nat) : Sig → List (Nat × Nat) → Nat → Prop
  | .C, Fs, j => ∃ a' b' Fs', Fs = (a', b') :: Fs' ∧ (Fs' = [] → T4 j) ∧
      ((2 ≤ b ∧ a' = a + 2 ∧ b' + 2 = b) ∨ (b ≤ 1 ∧ a ≤ a'))
  | .Bv n, Fs, j => b ≤ 1 ∧ a ≤ n + 1 ∧ (Fs = [] → Bare j)
  | .Bz n, Fs, j => b ≤ 1 ∧ a ≤ n ∧ (Fs = [] → Bare j)

theorem deepF (a b : Nat) (Ls : List (Nat × Nat)) (hL : BigL Ls) (i : Nat) (hi : i < 32) (ht : Ls = [] → T4 i)
    (ha : 8 ≤ a) (X : Tape) :
    ∃ (σ : Sig) (Fs : List (Nat × Nat)) (j : Nat), j < 32 ∧ Strong σ ∧ BigL Fs ∧ CopyOut a b σ Fs j ∧
      ∃ k, steps k ⟨X, encs ((a, b) :: Ls) (tl i), .A⟩ = some ⟨X, σ.tape (encs Fs (tl j)), σ.st⟩ := by
  obtain ⟨c, rfl⟩ : ∃ c, a = c + 8 := ⟨a - 8, by omega⟩
  rcases Nat.lt_or_ge b 2 with hb | hb
  · cases Ls with
    | nil =>
      rcases ht rfl with rfl | rfl | rfl | rfl
      · match b, hb with
        | 0, _ =>
          obtain ⟨k, h⟩ := e_tl27_0 c X
          exact ⟨.Bv (c + 7), [], 30, by decide, by simp only [Strong]; omega, BigL.nil,
            ⟨by omega, by omega, fun _ => by unfold Bare; omega⟩, k, h⟩
        | 1, _ =>
          obtain ⟨k, h⟩ := e_tl27_1 c X
          exact ⟨.C, [(c + 8, 0)], 31, by decide, trivial, BigL.lv (by unfold BigLv; omega) BigL.nil,
            ⟨c + 8, 0, [], rfl, fun _ => by unfold T4; omega, Or.inr ⟨by omega, Nat.le_refl _⟩⟩, k, h⟩
      · match b, hb with
        | 0, _ =>
          obtain ⟨k, h⟩ := e_tl28_0 c X
          exact ⟨.Bv (c + 7), [(6, 2)], 7, by decide, by simp only [Strong]; omega, BigL.lv (by unfold BigLv; omega) BigL.nil,
            ⟨by omega, by omega, fun h => absurd h (List.cons_ne_nil _ _)⟩, k, h⟩
        | 1, _ =>
          obtain ⟨k, h⟩ := e_tl28_1 c X
          exact ⟨.C, [(c + 8, 0), (0, 0), (0, 0), (0, 0), (0, 6)], 7, by decide, trivial, BigL.lv (by unfold BigLv; omega) (BigL.q (by omega) BigL.nil),
            ⟨c + 8, 0, _, rfl, fun h => absurd h (List.cons_ne_nil _ _), Or.inr ⟨by omega, Nat.le_refl _⟩⟩, k, h⟩
      · match b, hb with
        | 0, _ =>
          obtain ⟨k, h⟩ := e_tl30_0 c X
          exact ⟨.Bv (c + 7), [(2, 6)], 8, by decide, by simp only [Strong]; omega, BigL.lv (by unfold BigLv; omega) BigL.nil,
            ⟨by omega, by omega, fun h => absurd h (List.cons_ne_nil _ _)⟩, k, h⟩
        | 1, _ =>
          obtain ⟨k, h⟩ := e_tl30_1 c X
          exact ⟨.C, [(c + 8, 0), (0, 8)], 8, by decide, trivial, BigL.lv (by unfold BigLv; omega) (BigL.lv (by unfold BigLv; omega) BigL.nil),
            ⟨c + 8, 0, _, rfl, fun h => absurd h (List.cons_ne_nil _ _), Or.inr ⟨by omega, Nat.le_refl _⟩⟩, k, h⟩
      · match b, hb with
        | 0, _ =>
          obtain ⟨k, h⟩ := e_tl31_0 c X
          exact ⟨.Bz (c + 8), [], 30, by decide, by simp only [Strong]; omega, BigL.nil,
            ⟨by omega, by omega, fun _ => by unfold Bare; omega⟩, k, h⟩
        | 1, _ =>
          obtain ⟨k, h⟩ := e_tl31_1 c X
          exact ⟨.Bv (c + 9), [], 30, by decide, by simp only [Strong]; omega, BigL.nil,
            ⟨by omega, by omega, fun _ => by unfold Bare; omega⟩, k, h⟩
    | cons l L =>
      have hz : ∃ z : Bool × Nat, zlev z = (c + 8, b) ∧ z.2 = c + 2 := by
        match b, hb with
        | 0, _ => exact ⟨(false, c + 2), rfl, rfl⟩
        | 1, _ => exact ⟨(true, c + 2), rfl, rfl⟩
      obtain ⟨⟨zb, zc⟩, hz, hzc⟩ := hz
      simp only at hzc
      subst hzc
      obtain ⟨σ, Fs, j, hj, hs, hF, hc, k₂, h₂⟩ := deep (l :: L) hL (List.cons_ne_nil _ _) i hi (Zl (zb, c + 2) X)
      obtain ⟨k₁, h₁⟩ := rpass (zb, c + 2) X (encs (l :: L) (tl i))
      obtain ⟨k₃, h₃⟩ := lpass (zb, c + 2) (σ, Fs) X (tl j) (good_of_strong σ Fs j hj hs)
      obtain ⟨hs', hF'⟩ := big_lstep zb (c + 2) (by omega) σ Fs hs hF
      refine ⟨_, _, j, hj, hs', hF', ?_, k₁ + (k₂ + k₃), ?_⟩
      · have hb' : (zb = false → b = 0) ∧ (zb = true → b = 1) := by
          simp only [zlev] at hz
          cases zb <;> simp_all
        cases zb <;> cases σ with
        | C =>
          simp only [lstep, CopyOut]
          first
          | exact ⟨by omega, by omega, fun h => bare_of_cend j (hc h rfl)⟩
          | exact ⟨by omega, by omega, fun h => bare_of_cend j (hc h rfl)⟩
        | Bv n =>
          simp only [Strong] at hs
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
          simp only [lstep, CopyOut]
          first
          | exact ⟨by omega, by omega, fun h => absurd h (List.cons_ne_nil _ _)⟩
          | exact ⟨c + 8, 0, _, rfl, fun h => absurd h (List.cons_ne_nil _ _), Or.inr ⟨by omega, Nat.le_refl _⟩⟩
        | Bz n =>
          simp only [Strong] at hs
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
          simp only [lstep, CopyOut]
          first
          | exact ⟨by omega, by omega, fun h => absurd h (List.cons_ne_nil _ _)⟩
          | exact ⟨c + 8, 0, _, rfl, fun h => absurd h (List.cons_ne_nil _ _), Or.inr ⟨by omega, Nat.le_refl _⟩⟩
      · rw [← hz] at *
        simpa only [encs] using steps_seq trans h₁ (steps_seq trans h₂ h₃)
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    refine ⟨.C, (c + 10, b) :: Ls, i, hi, trivial, BigL.lv (by unfold BigLv; omega) hL,
      ⟨c + 10, b, Ls, rfl, ht, Or.inl ⟨by omega, by omega, rfl⟩⟩, 16 * (c + 7) + 40, ?_⟩
    have h := tickG (c + 7) b X (encs Ls (tl i))
    simpa only [encs, Sig.tape, Sig.st] using h

/-! ## Phases of a block front -/

theorem abR (r : Nat) (hr : r ≤ 2) (m v x : Nat) (R : Tape) :
    ∃ k, steps k (cfg 0 (lv (x + 2) r (Bk (v + 2) (m + 8) R))) = some (cfg 0 (lv (x + v + 16) (m + r) R)) := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact ⟨_, e_ab0 m v x R⟩
  · exact ⟨_, e_ab1 m v x R⟩
  · exact ⟨_, e_ab2 m v x R⟩

theorem pzR (r : Nat) (hr : r ≤ 2) (m v x : Nat) (R : Tape) :
    ∃ k, steps k (cfg 0 (lv (x + 2) r (Bk 10 0 (Bk (v + 2) (m + 12) R)))) =
      some (cfg 0 (lv (x + v + 30) (m + 2 + r) R)) := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact ⟨_, e_pz0 m v x R⟩
  · exact ⟨_, e_pz1 m v x R⟩
  · exact ⟨_, e_pz2 m v x R⟩

theorem pfR (r : Nat) (hr : r ≤ 2) (m v x : Nat) (R : Tape) :
    ∃ k, steps k (cfg 0 (lv (x + 2) r (Bk 10 4 (Bk (v + 2) (m + 12) R)))) =
      some (cfg 0 (lv (x + v + 34) (m + 3 + r) R)) := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · exact ⟨_, e_pf0 m v x R⟩
  · exact ⟨_, e_pf1 m v x R⟩
  · exact ⟨_, e_pf2 m v x R⟩

/-- Sweeps on the front, then the block behind it is absorbed. -/
theorem absorb1 (X Y v M : Nat) (R : Tape) (h1 : 2 ≤ X + 4 * (Y / 3)) (hv : 2 ≤ v) (hM : 8 ≤ M) :
    ∃ k, steps k (cfg 0 (lv X Y (Bk v M R))) = some (cfg 0 (lv (X + 4 * (Y / 3) + v + 12) (M - 8 + Y % 3) R)) := by
  have hph := phase 0 X (Y / 3) (Y % 3) (Bk v M R)
  rw [show 3 * (Y / 3) + Y % 3 = Y by omega] at hph
  obtain ⟨x, hx⟩ : ∃ x, X + 4 * (Y / 3) = x + 2 := ⟨X + 4 * (Y / 3) - 2, by omega⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 := ⟨v - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 8 := ⟨M - 8, by omega⟩
  rw [hx] at hph
  obtain ⟨k, h2⟩ := abR (Y % 3) (by omega) m v' x R
  rw [hx, show x + 2 + (v' + 2) + 12 = x + v' + 16 by omega, show m + 8 - 8 + Y % 3 = m + Y % 3 by omega]
  exact ⟨_, steps_seq trans hph h2⟩

/-- The same with the small block `B 10 0` and the block after it. -/
theorem absorbZ (X Y v M : Nat) (R : Tape) (h1 : 2 ≤ X + 4 * (Y / 3)) (hv : 2 ≤ v) (hM : 12 ≤ M) :
    ∃ k, steps k (cfg 0 (lv X Y (Bk 10 0 (Bk v M R)))) =
      some (cfg 0 (lv (X + 4 * (Y / 3) + v + 26) (M - 10 + Y % 3) R)) := by
  have hph := phase 0 X (Y / 3) (Y % 3) (Bk 10 0 (Bk v M R))
  rw [show 3 * (Y / 3) + Y % 3 = Y by omega] at hph
  obtain ⟨x, hx⟩ : ∃ x, X + 4 * (Y / 3) = x + 2 := ⟨X + 4 * (Y / 3) - 2, by omega⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 := ⟨v - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 12 := ⟨M - 12, by omega⟩
  rw [hx] at hph
  obtain ⟨k, h2⟩ := pzR (Y % 3) (by omega) m v' x R
  rw [hx, show x + 2 + (v' + 2) + 26 = x + v' + 30 by omega, show m + 12 - 10 + Y % 3 = m + 2 + Y % 3 by omega]
  exact ⟨_, steps_seq trans hph h2⟩

/-- The same with the small block `B 10 4` and the block after it. -/
theorem absorbF (X Y v M : Nat) (R : Tape) (h1 : 2 ≤ X + 4 * (Y / 3)) (hv : 2 ≤ v) (hM : 12 ≤ M) :
    ∃ k, steps k (cfg 0 (lv X Y (Bk 10 4 (Bk v M R)))) =
      some (cfg 0 (lv (X + 4 * (Y / 3) + v + 30) (M - 9 + Y % 3) R)) := by
  have hph := phase 0 X (Y / 3) (Y % 3) (Bk 10 4 (Bk v M R))
  rw [show 3 * (Y / 3) + Y % 3 = Y by omega] at hph
  obtain ⟨x, hx⟩ : ∃ x, X + 4 * (Y / 3) = x + 2 := ⟨X + 4 * (Y / 3) - 2, by omega⟩
  obtain ⟨v', rfl⟩ : ∃ v', v = v' + 2 := ⟨v - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 12 := ⟨M - 12, by omega⟩
  rw [hx] at hph
  obtain ⟨k, h2⟩ := pfR (Y % 3) (by omega) m v' x R
  rw [hx, show x + 2 + (v' + 2) + 30 = x + v' + 34 by omega, show m + 12 - 9 + Y % 3 = m + 3 + Y % 3 by omega]
  exact ⟨_, steps_seq trans hph h2⟩

/-- The last phase of a block front: sweeps, then the phase end with the carry into everything behind it. -/
theorem eEnd (X Y : Nat) (R : Tape) (hR : DeepT R) (h1 : 2 ≤ X + 4 * (Y / 3)) :
    ∃ (σ : Sig) (T' : Tape), DeepT T' ∧
      ∃ k, steps k (cfg 0 (lv X Y R)) = some (nres (Y % 3) 0 (X + 4 * (Y / 3) - 2) σ T') := by
  have hph := phase 0 X (Y / 3) (Y % 3) R
  rw [show 3 * (Y / 3) + Y % 3 = Y by omega, show X + 4 * (Y / 3) = X + 4 * (Y / 3) - 2 + 2 by omega] at hph
  obtain ⟨σ, T', hT', k, h2⟩ := nEnd (Y % 3) (by omega) 0 (X + 4 * (Y / 3) - 2) R hR
  exact ⟨σ, T', hT', _, steps_seq trans hph h2⟩

/-! ## The closed set -/

/-- The configurations the run keeps coming back to: a clean phase start `N`, the start of the y ≡ 1 regime (`cfgOne`),
and a copy stage; each with the tape behind it in the closed set of `Deep.lean`, and with the sizes that keep the
next stage going. -/
def Fam (c : Config) : Prop :=
  (∃ p y T, c = cfg p (lv 0 y T) ∧ DeepT T ∧ p % 2 = 0 ∧ 5 * p + 40 ≤ y) ∨
  (∃ p X T, c = cfgOne p X T ∧ DeepT T ∧ p % 2 = 0 ∧ 6 * p + 44 ≤ X) ∨
  (∃ n wa a b Ls i, c = Cp n wa (encs ((a, b) :: Ls) (tl i)) ∧ (wa = 6 ∨ wa = 10 ∨ wa = 14 ∨ 18 ≤ wa) ∧
    BigL Ls ∧ i < 32 ∧ (Ls = [] → T4 i) ∧ 20 ≤ a ∧ 22 ≤ a + b - b % 2 ∧ 16 ≤ n + b)

theorem famNres (r : Nat) (hr : r ≤ 2) (p x : Nat) (σ : Sig) (T : Tape) (hT : DeepT T) (hp : p % 2 = 0)
    (h1 : 5 * p + 50 ≤ x + 2) (h2 : 6 * p + 44 ≤ x + 2) : Fam (nres r p x σ T) := by
  obtain rfl | rfl | rfl : r = 0 ∨ r = 1 ∨ r = 2 := by omega
  · cases σ with
    | C => exact Or.inl ⟨p + 2, x + 2, T, rfl, hT, by omega, by omega⟩
    | Bv n => exact Or.inr (Or.inl ⟨p, x + 2, T, rfl, hT, hp, by omega⟩)
    | Bz n => exact Or.inr (Or.inl ⟨p, x + 2, T, rfl, hT, hp, by omega⟩)
  · cases σ with
    | C => exact Or.inr (Or.inl ⟨p, x + 4, T, rfl, hT, hp, by omega⟩)
    | Bv n => exact Or.inl ⟨p + 2, x + 2, T, rfl, hT, by omega, by omega⟩
    | Bz n => exact Or.inl ⟨p + 2, x + 2, T, rfl, hT, by omega, by omega⟩
  · cases σ with
    | C => exact Or.inl ⟨p + 2, x + 4, T, rfl, hT, by omega, by omega⟩
    | Bv n => exact Or.inl ⟨p + 2, x + 4, T, rfl, hT, by omega, by omega⟩
    | Bz n => exact Or.inl ⟨p + 2, x + 4, T, rfl, hT, by omega, by omega⟩

theorem eFam (X Y : Nat) (R : Tape) (hR : DeepT R) (h : 50 ≤ X) :
    ∃ k c', steps k (cfg 0 (lv X Y R)) = some c' ∧ Fam c' := by
  obtain ⟨σ, T', hT', k, hk⟩ := eEnd X Y R hR (by omega)
  exact ⟨k, _, hk, famNres (Y % 3) (by omega) 0 _ σ T' hT' rfl (by omega) (by omega)⟩

/-- A block front made by `Cq` ends its phases in the closed set. -/
theorem cqFam (n wa v0 M : Nat) (F : Tape) (hF : DeepT F) (hw : wa = 6 ∨ wa = 10 ∨ wa = 14 ∨ 18 ≤ wa)
    (hv0 : v0 = 2 ∨ v0 = 6) (hM : 17 ≤ M) (hn : 15 ≤ n) :
    ∃ k c', steps k (Cq (n + 2) (wa - 1) (enc v0 M F)) = some c' ∧ Fam c' := by
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 12 := ⟨M - 12, by omega⟩
  have hc : ∀ (B : Tape) (k₀ : Nat), steps k₀ (Cq (n + 2) (wa - 1) (enc v0 (m + 12) F)) = some (cfg 0 (lv 0 (n + 2) B)) →
      (∃ k c', steps k (cfg 0 (lv 0 (n + 2) B)) = some c' ∧ Fam c') →
      ∃ k c', steps k (Cq (n + 2) (wa - 1) (enc v0 (m + 12) F)) = some c' ∧ Fam c' := by
    intro B k₀ h₀ ⟨k, c', h, hf⟩
    exact ⟨_, c', steps_seq trans h₀ h, hf⟩
  rcases hw with rfl | rfl | rfl | hw
  · have h₀ : ∃ k₀, steps k₀ (Cq (n + 2) (6 - 1) (enc v0 (m + 12) F)) =
        some (cfg 0 (lv 0 (n + 2) (Bk (v0 + 18) (m + 3) F))) := by
      rcases hv0 with rfl | rfl
      · exact ⟨_, e_cq5_2 m n F⟩
      · exact ⟨_, e_cq5_6 m n F⟩
    obtain ⟨k₀, h₀⟩ := h₀
    refine hc _ k₀ h₀ ?_
    obtain ⟨k₁, h₁⟩ := absorb1 0 (n + 2) (v0 + 18) (m + 3) F (by omega) (by omega) (by omega)
    obtain ⟨k₂, c', h₂, hf⟩ := eFam (0 + 4 * ((n + 2) / 3) + (v0 + 18) + 12) ((m + 3) - 8 + (n + 2) % 3) F hF (by omega)
    exact ⟨_, c', steps_seq trans h₁ h₂, hf⟩
  · have h₀ : ∃ k₀, steps k₀ (Cq (n + 2) (10 - 1) (enc v0 (m + 12) F)) =
        some (cfg 0 (lv 0 (n + 2) (Bk 10 0 (Bk (v0 + 4) (m + 9) F)))) := by
      rcases hv0 with rfl | rfl
      · exact ⟨_, e_cq9_2 m n F⟩
      · exact ⟨_, e_cq9_6 m n F⟩
    obtain ⟨k₀, h₀⟩ := h₀
    refine hc _ k₀ h₀ ?_
    obtain ⟨k₁, h₁⟩ := absorbZ 0 (n + 2) (v0 + 4) (m + 9) F (by omega) (by omega) (by omega)
    obtain ⟨k₂, c', h₂, hf⟩ := eFam (0 + 4 * ((n + 2) / 3) + (v0 + 4) + 26) ((m + 9) - 10 + (n + 2) % 3) F hF (by omega)
    exact ⟨_, c', steps_seq trans h₁ h₂, hf⟩
  · have h₀ : ∃ k₀, steps k₀ (Cq (n + 2) (14 - 1) (enc v0 (m + 12) F)) =
        some (cfg 0 (lv 0 (n + 2) (Bk 10 4 (Bk (v0 + 4) (m + 9) F)))) := by
      rcases hv0 with rfl | rfl
      · exact ⟨_, e_cq13_2 m n F⟩
      · exact ⟨_, e_cq13_6 m n F⟩
    obtain ⟨k₀, h₀⟩ := h₀
    refine hc _ k₀ h₀ ?_
    obtain ⟨k₁, h₁⟩ := absorbF 0 (n + 2) (v0 + 4) (m + 9) F (by omega) (by omega) (by omega)
    obtain ⟨k₂, c', h₂, hf⟩ := eFam (0 + 4 * ((n + 2) / 3) + (v0 + 4) + 30) ((m + 9) - 9 + (n + 2) % 3) F hF (by omega)
    exact ⟨_, c', steps_seq trans h₁ h₂, hf⟩
  · obtain ⟨w, rfl⟩ : ∃ w, wa = w + 16 := ⟨wa - 16, by omega⟩
    have h₀ : ∃ k₀, steps k₀ (Cq (n + 2) (w + 16 - 1) (enc v0 (m + 12) F)) =
        some (cfg 0 (lv 0 (n + 2) (Bk 10 (w + 6) (Bk (v0 + 4) (m + 9) F)))) := by
      rw [show w + 16 - 1 = w + 15 by omega]
      rcases hv0 with rfl | rfl
      · exact ⟨_, e_cqG2 m n w F⟩
      · exact ⟨_, e_cqG6 m n w F⟩
    obtain ⟨k₀, h₀⟩ := h₀
    refine hc _ k₀ h₀ ?_
    obtain ⟨k₁, h₁⟩ := absorb1 0 (n + 2) 10 (w + 6) (Bk (v0 + 4) (m + 9) F) (by omega) (by omega) (by omega)
    obtain ⟨k₂, h₂⟩ := absorb1 (0 + 4 * ((n + 2) / 3) + 10 + 12) (w + 6 - 8 + (n + 2) % 3) (v0 + 4) (m + 9) F
      (by omega) (by omega) (by omega)
    obtain ⟨k₃, c', h₃, hf⟩ := eFam (0 + 4 * ((n + 2) / 3) + 10 + 12 + 4 * ((w + 6 - 8 + (n + 2) % 3) / 3) + (v0 + 4) + 12) ((m + 9) - 8 + (w + 6 - 8 + (n + 2) % 3) % 3) F hF (by omega)
    exact ⟨_, c', steps_seq trans h₁ (steps_seq trans h₂ h₃), hf⟩

/-! ## Each family comes back to the closed set -/

theorem stepN (p y : Nat) (T : Tape) (hT : DeepT T) (hp : p % 2 = 0) (hy : 5 * p + 40 ≤ y) :
    ∃ k c', 0 < k ∧ steps k (cfg p (lv 0 y T)) = some c' ∧ Fam c' := by
  obtain ⟨k, hk⟩ : ∃ k, y / 3 = k + 1 := ⟨y / 3 - 1, by omega⟩
  have h₁ := phase p 0 (k + 1) (y % 3) T
  rw [show 3 * (k + 1) + y % 3 = y by omega, show 0 + 4 * (k + 1) = 4 * k + 2 + 2 by omega] at h₁
  obtain ⟨σ, T', hT', n, h₂⟩ := nEnd (y % 3) (by omega) p (4 * k + 2) T hT
  refine ⟨_, _, ?_, steps_seq trans h₁ h₂, famNres (y % 3) (by omega) p (4 * k + 2) σ T' hT' hp (by omega) (by omega)⟩
  simp only [pst]; omega

theorem stepOne (p X : Nat) (T : Tape) (hT : DeepT T) (hp : p % 2 = 0) (hX : 6 * p + 44 ≤ X) :
    ∃ k c', 0 < k ∧ steps k (cfgOne p X T) = some c' ∧ Fam c' := by
  obtain ⟨X', rfl⟩ : ∃ X', X = X' + 6 := ⟨X - 6, by omega⟩
  have h₁ := oneCounter p X' T
  obtain ⟨k₂, h₂⟩ := yStage (p + 1) X' T (by omega) (by omega)
  obtain ⟨Ls, i, rfl, hL, hi, hb⟩ := hT
  refine ⟨_, _, by omega, steps_seq trans h₁ h₂, Or.inr (Or.inr ⟨0, 2 * (p + 1) + 4, 6 * (p + 1) + 14,
    X' - 6 * (p + 1) - 8, Ls, i, rfl, by omega, hL, hi, fun h => ?_, by omega, by omega, by omega⟩)⟩
  have := hb h
  unfold Bare at this; unfold T4; omega

theorem bigL_tail {a b : Nat} {L : List (Nat × Nat)} (h : BigL ((a, b) :: L)) (ha : 1 ≤ a) : BigL L := by
  cases h with
  | lv _ h => exact h
  | q _ _ => omega

theorem stepCp (n wa a b : Nat) (Ls : List (Nat × Nat)) (i : Nat) (hw : wa = 6 ∨ wa = 10 ∨ wa = 14 ∨ 18 ≤ wa)
    (hL : BigL Ls) (hi : i < 32) (ht : Ls = [] → T4 i) (ha : 20 ≤ a) (hab : 22 ≤ a + b - b % 2)
    (hnb : 16 ≤ n + b) :
    ∃ k c', 0 < k ∧ steps k (Cp n wa (encs ((a, b) :: Ls) (tl i))) = some c' ∧ Fam c' := by
  obtain ⟨w, rfl⟩ : ∃ w, wa = w + 2 := ⟨wa - 2, by omega⟩
  have h₁ := e_cpx n w (encs ((a, b) :: Ls) (tl i))
  obtain ⟨σ, Fs, j, hj, hs, hF, hout, k₂, h₂⟩ := deepF a b Ls hL i hi ht (by omega) (LX n w)
  cases σ with
  | C =>
    obtain ⟨a', b', Fs', rfl, ht', hcase⟩ := hout
    have ha' : 20 ≤ a' := by omega
    obtain ⟨T', hT'⟩ := enc_head a' b' (encs Fs' (tl j))
    have h₃ := e_cpC n w T'
    simp only [Sig.tape, Sig.st, encs] at h₂
    rw [hT'] at h₂
    refine ⟨_, _, by omega, steps_seq trans h₁ (steps_seq trans h₂ h₃), Or.inr (Or.inr ⟨n + 2, w + 2, a', b', Fs', j,
      by simp only [encs, hT'], hw, bigL_tail hF (by omega), hj, ht', ha', by omega, by omega⟩)⟩
  | Bv N =>
    obtain ⟨hb1, hN, hnil⟩ := hout
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
    have h₃ := e_cpBv m n w (encs Fs (tl j))
    obtain ⟨k₄, c', h₄, hf⟩ := cqFam n (w + 2) 2 m (encs Fs (tl j)) ⟨Fs, j, rfl, hF, hj, hnil⟩ hw (Or.inl rfl)
      (by omega) (by omega)
    rw [show w + 2 - 1 = w + 1 by omega] at h₄
    exact ⟨_, c', by omega, steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ h₄)), hf⟩
  | Bz N =>
    obtain ⟨hb1, hN, hnil⟩ := hout
    obtain ⟨m, rfl⟩ : ∃ m, N = m + 6 := ⟨N - 6, by omega⟩
    have h₃ := e_cpBz m n w (encs Fs (tl j))
    obtain ⟨k₄, c', h₄, hf⟩ := cqFam n (w + 2) 6 (m + 1) (encs Fs (tl j)) ⟨Fs, j, rfl, hF, hj, hnil⟩ hw (Or.inr rfl)
      (by omega) (by omega)
    rw [show w + 2 - 1 = w + 1 by omega] at h₄
    exact ⟨_, c', by omega, steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ h₄)), hf⟩

theorem famStep (c : Config) (h : Fam c) : ∃ k c', 0 < k ∧ steps k c = some c' ∧ Fam c' := by
  rcases h with ⟨p, y, T, rfl, hT, hp, hy⟩ | ⟨p, X, T, rfl, hT, hp, hX⟩ | ⟨n, wa, a, b, Ls, i, rfl, hw, hL, hi, ht, ha, hab, hnb⟩
  · exact stepN p y T hT hp hy
  · exact stepOne p X T hT hp hX
  · exact stepCp n wa a b Ls i hw hL hi ht ha hab hnb

/-- **The machine never halts from blank tape.** The run reaches the clean phase start of step 58,429, which is in
the closed set `Fam`, and from every configuration of `Fam` the run reaches another one in at least one step. -/
theorem never_halts : ¬ HaltsFromBlank := by
  have hP : ∀ N, ∃ m, N ≤ m ∧ ∃ c, steps m init = some c ∧ Fam c := by
    intro N
    induction N with
    | zero => exact ⟨58429, by omega, _, start, Or.inl ⟨2, 72, _, rfl, start_deep, rfl, by omega⟩⟩
    | succ N ih =>
      obtain ⟨m, hm, c, hc, hf⟩ := ih
      obtain ⟨k, c', hk, h, hf'⟩ := famStep c hf
      exact ⟨m + k, by omega, c', steps_seq trans hc h, hf'⟩
  exact not_halts_of_forall trans
    (forall_of_unbounded trans (fun m => ∃ c, steps m init = some c ∧ Fam c) hP (fun _ ⟨c, hc, _⟩ => ⟨c, hc⟩))

end H112769

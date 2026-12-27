import TM.FairShare

/-!
# How rarely a walk that moves down by one ever comes down to 0

A machine runs in rounds on a number `n` and a height `f ≥ 1`: with `r = n mod q` a round makes `p (n / q) + A f r` out of
`n`, and `f - 1 + s f r` out of `f` (so it goes down by at most one).  The machine cannot halt before the height is 0.

If `x = c / d` satisfies `x^(s f 0) + ... + x^(s f (q - 1)) ≤ q x` for every `f`, then `x^f` cannot grow on average, and so at most a share `x^f` of any
`q^k` starting numbers in a row lets the height come down to 0 within `k` rounds (`share`).  `rare` says this of the machine: from
all other starts it makes at least `k` steps.

Used by the five open machines whose counter is a walk of this kind, Antihydra among them (`lean/Rare.lean` in
their folders).
-/

namespace TM.WalkShare

open TM.FairShare

/-- The height `f` as a state: at 0 the walk ends. -/
def at' (f : Nat) : D := if f = 0 then .fin 0 else .run f

/-- The walk with the steps `s`. -/
def walk (q p : Nat) (hq : 0 < q) (A : Nat → Nat → Nat) (s : Nat → Nat → Nat) : Walk :=
  ⟨q, p, A, fun f r => at' (f - 1 + s f r), hq⟩

theorem S_le {g h : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t ≤ h t) → S n g ≤ S n h
  | 0, _ => Nat.le_refl _
  | n + 1, e => Nat.add_le_add (S_le fun t ht => e t (by omega)) (e n (by omega))

theorem S_scale (g : Nat → Nat) (a : Nat) : ∀ n, S n g * a = S n (fun t => g t * a)
  | 0 => by simp [S]
  | n + 1 => by simp only [S]; rw [Nat.add_mul, S_scale g a n]

variable {q p : Nat} {hq : 0 < q} {A s : Nat → Nat → Nat}

/-- **The weight `(c / d)^f` bounds the count.** -/
theorem cnt_le {c d U : Nat} (hd : 0 < d) (hs : ∀ f r, r < q → s f r ≤ U)
    (hx : ∀ f, S q (fun r => c ^ s f r * d ^ (U - s f r)) * d ≤ q * (c * d ^ U)) :
    ∀ k f, (walk q p hq A s).cnt 0 k (at' f) * d ^ f ≤ q ^ k * c ^ f
  | k, 0 => by
    have : (walk q p hq A s).cnt 0 k (at' 0) = q ^ k := by cases k <;> simp [at', Walk.cnt, walk]
    rw [this]; simp
  | 0, f + 1 => by simp [at', Walk.cnt]
  | k + 1, f + 1 => by
    have e : (walk q p hq A s).cnt 0 (k + 1) (at' (f + 1)) = S q (fun r => (walk q p hq A s).cnt 0 k (at' (f + s (f + 1) r))) := by
      simp [at', Walk.cnt, walk]
    rw [e]
    have h : S q (fun r => (walk q p hq A s).cnt 0 k (at' (f + s (f + 1) r))) * d ^ (f + U) ≤
        S q (fun r => c ^ s (f + 1) r * d ^ (U - s (f + 1) r)) * (q ^ k * c ^ f) := by
      rw [S_scale, S_scale]
      refine S_le fun r hr => ?_
      have i := cnt_le hd hs hx k (f + s (f + 1) r)
      have h₁ := hs (f + 1) r hr
      have e₁ : d ^ (f + U) = d ^ (f + s (f + 1) r) * d ^ (U - s (f + 1) r) := by rw [← Nat.pow_add]; congr 1; omega
      rw [e₁, ← Nat.mul_assoc]
      refine Nat.le_trans (Nat.mul_le_mul_right _ i) (Nat.le_of_eq ?_)
      rw [Nat.pow_add]; grind
    have hx' := hx (f + 1)
    generalize S q (fun r => (walk q p hq A s).cnt 0 k (at' (f + s (f + 1) r))) = B at h ⊢
    generalize S q (fun r => c ^ s (f + 1) r * d ^ (U - s (f + 1) r)) = V at h hx'
    have hU : 0 < d ^ U := Nat.pow_pos hd
    refine Nat.le_of_mul_le_mul_right (c := d ^ U) ?_ hU
    calc B * d ^ (f + 1) * d ^ U = B * d ^ (f + U) * d := by rw [Nat.pow_add, Nat.pow_succ]; grind
      _ ≤ V * (q ^ k * c ^ f) * d := Nat.mul_le_mul_right _ h
      _ = V * d * (q ^ k * c ^ f) := by grind
      _ ≤ q * (c * d ^ U) * (q ^ k * c ^ f) := Nat.mul_le_mul_right _ hx'
      _ = q ^ (k + 1) * c ^ (f + 1) * d ^ U := by rw [Nat.pow_succ, Nat.pow_succ]; grind

/-- **The share.**  Of any `q^k` starting numbers in a row at most a share `(c / d)^f` comes down from `f` to 0 within `k` rounds. -/
theorem share {P : Nat → Prop} (hU : Fair (walk q p hq A s) P) {c d U : Nat} (hd : 0 < d) (hs : ∀ f r, r < q → s f r ≤ U)
    (hx : ∀ f, S q (fun r => c ^ s f r * d ^ (U - s f r)) * d ≤ q * (c * d ^ U)) (k f N : Nat) (hf : 1 ≤ f) :
    S (q ^ k) (fun t => ind 0 ((walk q p hq A s).advs k (.run f, t + N)).1) * d ^ f ≤ q ^ k * c ^ f := by
  have h := count hU 0 k f N
  have e : at' f = .run f := by simp [at']; omega
  have i := cnt_le (p := p) (hq := hq) (A := A) hd hs hx k f
  rw [e, ← h] at i
  exact i

/-! ## The machine -/

variable {Q : Type} {tr : Q → Bool → Option (Bool × Dir × Q)}

/-- What a machine must do: from `C f n` a round takes at least one step, unless it ends at height 0. -/
def Rounds (tr : Q → Bool → Option (Bool × Dir × Q)) (W : Walk) (C : Nat → Nat → Cfg Q) (I : Nat → Prop) : Prop :=
  ∀ f n f' n', 1 ≤ f → I n → W.adv (.run f, n) = (.run f', n') → I n' ∧ ∃ m, 0 < m ∧ steps tr m (C f n) = some (C f' n')

theorem runs {C : Nat → Nat → Cfg Q} {I : Nat → Prop} (H : Rounds tr (walk q p hq A s) C I) : ∀ k f n, 1 ≤ f → I n →
    ind 0 ((walk q p hq A s).advs k (.run f, n)).1 = 0 → ∃ m c, k ≤ m ∧ steps tr m (C f n) = some c
  | 0, _, _, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | k + 1, f, n, hf, hn, h => by
    rw [Walk.advs] at h
    cases e : (walk q p hq A s).adv (.run f, n) with
    | mk d n' =>
      rw [e] at h
      have e₁ : at' (f - 1 + s f (n % q)) = d := congrArg Prod.fst e
      by_cases h0 : f - 1 + s f (n % q) = 0
      · rw [h0] at e₁
        subst e₁
        simp [at', advs_fin, ind] at h
      · rw [at', ite_eq_right h0] at e₁
        subst e₁
        obtain ⟨hn', m, hm, st⟩ := H _ _ _ _ hf hn e
        obtain ⟨m', c, hm', st'⟩ := runs H k _ _ (by omega) hn' h
        exact ⟨m + m', c, by omega, steps_seq tr st st'⟩

/-- **Halting is rare.**  Of any `q^k` starting numbers in a row, at most a share `(c / d)^f` halts within `k` steps from height `f`. -/
theorem rare {C : Nat → Nat → Cfg Q} {I : Nat → Prop} (H : Rounds tr (walk q p hq A s) C I) {P : Nat → Prop}
    (hU : Fair (walk q p hq A s) P) {c d U : Nat} (hd : 0 < d) (hs : ∀ f r, r < q → s f r ≤ U)
    (hx : ∀ f, S q (fun r => c ^ s f r * d ^ (U - s f r)) * d ≤ q * (c * d ^ U)) (k f N : Nat) (hf : 1 ≤ f) (hN : ∀ t, I (t + N)) :
    S (q ^ k) (fun t => if (steps tr k (C f (t + N))).isNone then 1 else 0) * d ^ f ≤ q ^ k * c ^ f := by
  refine Nat.le_trans (Nat.mul_le_mul_right _ (S_le fun t _ => ?_)) (share hU hd hs hx k f N hf)
  by_cases h : ind 0 ((walk q p hq A s).advs k (.run f, t + N)).1 = 0
  · obtain ⟨m, c', hm, st⟩ := runs H k f (t + N) hf (hN t) h
    rw [show m = k + (m - k) by omega] at st
    obtain ⟨c'', st'⟩ := steps_le tr st
    rw [st']; simp
  · split <;> omega

end TM.WalkShare

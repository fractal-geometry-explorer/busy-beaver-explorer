import ZoneSafe

/-!
# Many rounds at once

A round `R0 n T -> R0 n' T'` depends on `n` only through `(n - 1) mod 3`, and three more ones at the start are four
more ones at the end (`roundMapF_shift`).  So `k` rounds depend only on `n mod 3^k` (`iterF_shift`):

    iterF f (n, T) k = (n', T')   implies   iterF f (n + 3^k h, T) k = (n' + 4^k h, T').

* `fast` does `16 * 2^t` rounds by halving: the first half on `n mod 3^(8 * 2^t)`, then the second half likewise.  The
  tails are looked up in a table that is computed from the proved round map (`mkTab`), so it is right by construction;
  `fast_sound` says that `fast` agrees with `iterF`.
* `round_long`: a round from `R0 n T` takes more than `5 t^2` steps, `t = (n - 1) / 3`.
* `no_halt_of_fast`: the time that passing `16 * 2^t` rounds gives.
* `halts_shift`: if some starting length halts in round `k + 1`, so do all lengths `n + 3^(k+1) h`.

The long evaluation is in `OrbitLong.lean`; the distance from the empty tail to a halt is in `HaltDistance.lean`.
-/

namespace H176107

open TM TM.Zone

/-! ## Shifting the block of ones -/

theorem roundMapF_shift {f n n' : Nat} {T T' : List Bool} (hn : 7 ≤ n) (h : roundMapF f (n, T) = .next (n', T'))
    (a : Nat) : roundMapF f (n + 3 * a, T) = .next (n' + 4 * a, T') := by
  have hq : (n + 3 * a - 1) / 3 - 2 = (n - 1) / 3 - 2 + a := by omega
  have hr : (n + 3 * a - 1) % 3 = (n - 1) % 3 := by omega
  unfold roundMapF at h ⊢
  simp only [show ¬ n < 7 by omega, show ¬ n + 3 * a < 7 by omega, ite_false, hq, hr] at h ⊢
  split at h
  · next c' hc =>
    split at h
    · next N T₁ hd =>
      simp only [Res.next.injEq, Prod.mk.injEq] at h
      obtain ⟨h₁, rfl⟩ := h
      simp only [Res.next.injEq, Prod.mk.injEq, and_true]
      omega
    · cases h
  · cases h
  · cases h

theorem roundMapF_shift_halt {f n : Nat} {T : List Bool} (hn : 7 ≤ n) (h : roundMapF f (n, T) = .halt)
    (a : Nat) : roundMapF f (n + 3 * a, T) = .halt := by
  have hr : (n + 3 * a - 1) % 3 = (n - 1) % 3 := by omega
  unfold roundMapF at h ⊢
  simp only [show ¬ n < 7 by omega, show ¬ n + 3 * a < 7 by omega, ite_false, hr] at h ⊢
  split at h
  · split at h <;> cases h
  · rfl
  · cases h

theorem iterF_ge {f n : Nat} {T : List Bool} (hn : 7 ≤ n) : ∀ {k n' T'}, iterF f (n, T) k = .next (n', T') → 7 ≤ n' := by
  intro k n' T' h
  cases k with
  | zero => simp only [iterF, Res.next.injEq, Prod.mk.injEq] at h; omega
  | succ k =>
    simp only [iterF] at h
    split at h
    · have := roundMapF_ge h; simp only at this; omega
    · next hx => exact absurd h (hx _)

/-- **`k` rounds see only `n mod 3^k`.** -/
theorem iterF_shift {f n : Nat} {T : List Bool} (hn : 7 ≤ n) (a : Nat) : ∀ (k : Nat) {n' T'} (b : Nat),
    iterF f (n, T) k = .next (n', T') → iterF f (n + 3 ^ (k + b) * a, T) k = .next (n' + 4 ^ k * (3 ^ b * a), T') := by
  intro k
  induction k with
  | zero =>
    intro n' T' b h
    simp only [iterF, Res.next.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ k ih =>
    intro n' T' b h
    simp only [iterF] at h ⊢
    cases e : iterF f (n, T) k with
    | next y =>
      obtain ⟨m, S⟩ := y
      rw [e] at h
      have h₁ := ih (b + 1) e
      rw [show k + (b + 1) = k + 1 + b by omega] at h₁
      rw [h₁]
      have h₂ := roundMapF_shift (iterF_ge hn e) h (4 ^ k * (3 ^ b * a))
      rw [show 4 ^ k * (3 ^ (b + 1) * a) = 3 * (4 ^ k * (3 ^ b * a)) by
        rw [Nat.pow_succ, Nat.mul_comm (3 ^ b) 3, Nat.mul_assoc, Nat.mul_left_comm]]
      rw [show 4 ^ (k + 1) * (3 ^ b * a) = 4 * (4 ^ k * (3 ^ b * a)) by
        rw [Nat.pow_succ, Nat.mul_comm (4 ^ k) 4, Nat.mul_assoc]]
      exact h₂
    | halt => rw [e] at h; cases h
    | stuck => rw [e] at h; cases h

/-- If a starting length halts in round `k + 1`, so does every length `3^(k+1) a` longer. -/
theorem iterF_shift_halt {f n k : Nat} {T T' : List Bool} {n' : Nat} (hn : 7 ≤ n)
    (h : iterF f (n, T) k = .next (n', T')) (h' : roundMapF f (n', T') = .halt) (a : Nat) :
    iterF f (n + 3 ^ (k + 1) * a, T) (k + 1) = .halt := by
  simp only [iterF]
  rw [iterF_shift hn a k 1 h]
  simp only
  rw [show 4 ^ k * (3 ^ 1 * a) = 3 * (4 ^ k * a) by simp only [Nat.pow_one, Nat.mul_left_comm]]
  exact roundMapF_shift_halt (iterF_ge hn h) h' _

theorem halts_shift {f n k : Nat} {T T' : List Bool} {n' : Nat} (hn : 7 ≤ n)
    (h : iterF f (n, T) k = .next (n', T')) (h' : roundMapF f (n', T') = .halt) (a : Nat) :
    Halts trans (R0 (n + 3 ^ (k + 1) * a) T) :=
  halts_of_iterF f (n + 3 ^ (k + 1) * a, T) _ (iterF_shift_halt hn h h' a)

theorem iterF_add (f : Nat) (x : Nat × List Bool) (i : Nat) : ∀ j y, iterF f x i = .next y →
    iterF f x (i + j) = iterF f y j := by
  intro j
  induction j with
  | zero => intro y h; exact h
  | succ j ih => intro y h; rw [← Nat.add_assoc]; simp only [iterF]; rw [ih y h]

/-! ## How long a round takes -/

theorem sweeps_long (T : List Bool) : ∀ t k c, ∃ s, 5 * (t * t) + 10 * (k * t) ≤ s ∧
    steps s (X k (c + 1 + 3 * t) T) = some (X (k + t) (c + 1) T) := by
  intro t
  induction t with
  | zero => intro k c; exact ⟨0, by simp, rfl⟩
  | succ t ih =>
    intro k c
    obtain ⟨s, hb, hs⟩ := ih (k + 1) c
    have e : c + 1 + 3 * (t + 1) = (c + 3 * t) + 4 := by omega
    have h1 := one_sweep k (c + 3 * t) T
    rw [show c + 3 * t + 1 = c + 1 + 3 * t by omega] at h1
    rw [show k + 1 + t = k + (t + 1) by omega] at hs
    refine ⟨10 * k + 45 + s, ?_, by rw [e]; exact steps_seq trans h1 hs⟩
    have e₁ : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by rw [Nat.add_mul, Nat.mul_add]; omega
    have e₂ : k * (t + 1) = k * t + k := Nat.mul_succ k t
    have e₃ : (k + 1) * t = k * t + t := Nat.succ_mul k t
    omega

/-- The sweeps of the round from `R0 n T` alone take more than `5 ((n - 1) / 3)^2` steps. -/
theorem round_long {n : Nat} (hn : 1 ≤ n) (T : List Bool) :
    ∃ s c, 5 * (((n - 1) / 3) * ((n - 1) / 3)) ≤ s ∧ steps s (R0 n T) = some c := by
  have h1 := first (n - 1) T
  rw [show n - 1 + 1 = (n - 1) % 3 + 1 + 3 * ((n - 1) / 3) by omega] at h1
  obtain ⟨s, hb, hs⟩ := sweeps_long T ((n - 1) / 3) 0 ((n - 1) % 3)
  have h := steps_seq trans h1 hs
  rw [show (n - 1) % 3 + 1 + 3 * ((n - 1) / 3) = n by omega] at h
  exact ⟨60 + 35 + s, _, by omega, h⟩

/-! ## The table of tails -/

/-- The answer of the round map for a tail and `n = 7 + c`: the number `N` of ones, and the next tail. -/
def cell (f : Nat) (tails : Array (List Bool)) (i : Nat) : Option (Nat × Nat) :=
  match tails[i / 3]? with
  | none => none
  | some T =>
    match roundMapF f (7 + i % 3, T) with
    | .next (N, T') =>
      match tails.findIdx? (· == T') with
      | some j => if tails[j]? = some T' then some (N, j) else none
      | none => none
    | _ => none

/-- Entry `3 i + c` is the round from tail `i` with `(n - 1) mod 3 = c`. -/
def mkTab (f : Nat) (tails : Array (List Bool)) : Array (Option (Nat × Nat)) :=
  Array.ofFn (n := 3 * tails.size) (fun i => cell f tails i.1)

/-- A round, by the table. -/
@[inline] def look (tab : Array (Option (Nat × Nat))) (n i : Nat) : Option (Nat × Nat) :=
  match tab[3 * i + (n - 7) % 3]? with
  | some (some (N, j)) => some (4 * ((n - 7) / 3) + N, j)
  | _ => none

theorem look_sound {f : Nat} {tails : Array (List Bool)} {n i n' j : Nat} {T : List Bool} (hn : 7 ≤ n)
    (hT : tails[i]? = some T) (h : look (mkTab f tails) n i = some (n', j)) :
    ∃ T', tails[j]? = some T' ∧ roundMapF f (n, T) = .next (n', T') := by
  unfold look at h
  split at h
  · next N j' hc =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, hc⟩ := Array.getElem?_eq_some_iff.mp hc
    simp only [mkTab, Array.getElem_ofFn] at hc
    unfold cell at hc
    rw [show (3 * i + (n - 7) % 3) / 3 = i by omega, show (3 * i + (n - 7) % 3) % 3 = (n - 7) % 3 by omega, hT] at hc
    simp only at hc
    split at hc
    · next N₁ T' hr =>
      split at hc
      · split at hc
        · next hj =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, rfl⟩ := hc
          refine ⟨T', hj, ?_⟩
          have := roundMapF_shift (by omega) hr ((n - 7) / 3)
          rw [show 7 + (n - 7) % 3 + 3 * ((n - 7) / 3) = n by omega] at this
          rw [this, Nat.add_comm]
        · cases hc
      · cases hc
    · cases hc
  · cases h

/-! ## Rounds by halving -/

/-- `k` rounds by the table. -/
def loop (tab : Array (Option (Nat × Nat))) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, i => some (n, i)
  | k + 1, n, i =>
    match look tab n i with
    | some (n', j) => loop tab k n' j
    | none => none

/-- Do `g`, which makes `s` rounds, on `n` reduced mod `3^s`, and put the rest back on. -/
@[inline] def low (g : Nat → Nat → Option (Nat × Nat)) (s n i : Nat) : Option (Nat × Nat) :=
  let p := 3 ^ s
  match g (7 + (n - 7) % p) i with
  | some (n', j) => some (n' + ((n - 7) / p) <<< (2 * s), j)
  | none => none

/-- `16 * 2^t` rounds. -/
def fast (tab : Array (Option (Nat × Nat))) : Nat → Nat → Nat → Option (Nat × Nat)
  | 0, n, i => loop tab 16 n i
  | t + 1, n, i =>
    match low (fast tab t) (16 * 2 ^ t) n i with
    | some (n', j) => low (fast tab t) (16 * 2 ^ t) n' j
    | none => none

/-- `g` makes `s` rounds of the round map. -/
def Does (f : Nat) (tails : Array (List Bool)) (s : Nat) (g : Nat → Nat → Option (Nat × Nat)) : Prop :=
  ∀ n i n' j T, 7 ≤ n → tails[i]? = some T → g n i = some (n', j) →
    ∃ T', tails[j]? = some T' ∧ iterF f (n, T) s = .next (n', T')

theorem loop_sound (f : Nat) (tails : Array (List Bool)) : ∀ k, Does f tails k (loop (mkTab f tails) k) := by
  intro k
  induction k with
  | zero =>
    intro n i n' j T _ hT h
    simp only [loop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨T, hT, rfl⟩
  | succ k ih =>
    intro n i n' j T hn hT h
    simp only [loop] at h
    split at h
    · next n₁ i₁ hl =>
      obtain ⟨T₁, hT₁, h₁⟩ := look_sound hn hT hl
      have hg := roundMapF_ge h₁
      obtain ⟨T', hT', h₂⟩ := ih n₁ i₁ n' j T₁ (by simp only at hg; omega) hT₁ h
      refine ⟨T', hT', ?_⟩
      rw [iterF_succ, h₁]
      exact h₂
    · cases h

theorem low_sound {f s : Nat} {tails : Array (List Bool)} {g : Nat → Nat → Option (Nat × Nat)}
    (hg : Does f tails s g) : Does f tails s (low g s) := by
  intro n i n' j T hn hT h
  simp only [low] at h
  split at h
  · next n₁ j₁ hl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨T', hT', h₁⟩ := hg _ _ _ _ T (by omega) hT hl
    refine ⟨T', hT', ?_⟩
    have := iterF_shift (by omega) ((n - 7) / 3 ^ s) s 0 h₁
    rw [Nat.add_zero, show 7 + (n - 7) % 3 ^ s + 3 ^ s * ((n - 7) / 3 ^ s) = n by
      have := Nat.mod_add_div (n - 7) (3 ^ s); omega] at this
    rw [this, Nat.shiftLeft_eq, Nat.pow_zero, Nat.one_mul, Nat.pow_mul, Nat.mul_comm]
  · cases h

theorem does_two {f s : Nat} {tails : Array (List Bool)} {g : Nat → Nat → Option (Nat × Nat)}
    (hg : Does f tails s g) : Does f tails (s + s)
      (fun n i => match g n i with | some (n', j) => g n' j | none => none) := by
  intro n i n' j T hn hT h
  simp only at h
  split at h
  · next n₁ i₁ hl =>
    obtain ⟨T₁, hT₁, h₁⟩ := hg _ _ _ _ T hn hT hl
    obtain ⟨T', hT', h₂⟩ := hg _ _ _ _ T₁ (iterF_ge hn h₁) hT₁ h
    exact ⟨T', hT', by rw [iterF_add f _ s s _ h₁]; exact h₂⟩
  · cases h

/-- **`fast` makes `16 * 2^t` rounds.** -/
theorem fast_sound (f : Nat) (tails : Array (List Bool)) : ∀ t, Does f tails (16 * 2 ^ t) (fast (mkTab f tails) t) := by
  intro t
  induction t with
  | zero => exact loop_sound f tails 16
  | succ t ih =>
    have := does_two (low_sound ih)
    rw [show 16 * 2 ^ t + 16 * 2 ^ t = 16 * 2 ^ (t + 1) by rw [Nat.pow_succ]; omega] at this
    exact this

/-! ## The time -/

/-- `16 * 2^t` rounds from `(11, empty tail)` are passed, and the round after them takes at least `N` steps. -/
def passes (f : Nat) (tails : Array (List Bool)) (t N : Nat) : Bool :=
  tails[0]? == some [] &&
  match fast (mkTab f tails) t 11 0 with
  | some (n, _) => let q := (n - 1) / 3; decide (N ≤ 5 * (q * q))
  | none => false

theorem no_halt_of_fast {f t N : Nat} {tails : Array (List Bool)} (h : passes f tails t N = true) :
    (∃ x, orbitF f (16 * 2 ^ t) = .next x) ∧ ∃ c, steps N init = some c := by
  simp only [passes, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h0, h⟩ := h
  split at h
  · next n j hf =>
    have hN := of_decide_eq_true h
    obtain ⟨T', _, h₁⟩ := fast_sound f tails t 11 0 n j [] (by omega) h0 hf
    refine ⟨⟨_, h₁⟩, ?_⟩
    obtain ⟨a, ha⟩ := blank_to_11
    obtain ⟨b, _, hb⟩ := iterF_reach f _ _ _ h₁
    have hn := iterF_ge (by omega) h₁
    obtain ⟨s, c, hs, hc⟩ := round_long (n := n) (by omega) T'
    have h₂ := steps_seq trans (steps_seq trans ha hb) hc
    obtain ⟨r, hr⟩ : ∃ r, a + b + s = N + r := ⟨a + b + s - N, by omega⟩
    rw [hr] at h₂
    exact TM.steps_le trans h₂
  · cases h

end H176107

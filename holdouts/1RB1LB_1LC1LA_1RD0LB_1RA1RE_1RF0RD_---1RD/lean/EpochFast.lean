import Reset

/-!
# Many epochs at once

An epoch `(Y, T) -> (Y', T')` depends on `Y` only through its parity, and two more a's at the start are five more at the
end (`emap_shift`).  So `k` epochs depend only on `Y mod 2^k` (`iter_shift`):

    iter f (Y, T) k = (Y', T')   implies   iter f (Y + 2^k a, T) k = (Y' + 5^k a, T').

* `fast` makes `16 * 2^t` epochs by halving: the first half on `Y mod 2^(8 * 2^t)`, then the second half likewise.
  `fast_sound` says that it agrees with `iter`.
* `no_halt_of_fast`: the time that passing `16 * 2^t` epochs gives (an epoch from `Y` takes at least `30 (Y/2)^2` steps).
* `halts_shift`: if some counter halts in epoch `k + 1`, so do all counters `Y + 2^(k+1) a` with the same tail.
* `halts_T0`: with the tail `T0` of the run from blank tape itself, the counters `512 + 1024 a` halt in their tenth
  epoch, for every `a`.  So a proof that the machine runs forever must use the counter's value, not only its tail.

The long evaluation is in `EpochLong.lean`.
-/

namespace H89641

open TM

theorem emap_shift {f Y Y' : Nat} {T T' : List Bool} (h : emap f (Y, T) = .next (Y', T')) (a : Nat) :
    emap f (Y + 2 * a, T) = .next (Y' + 5 * a, T') := by
  have hq : (Y + 2 * a) / 2 = Y / 2 + a := by omega
  have hr : (Y + 2 * a) % 2 = Y % 2 := by omega
  unfold emap at h ⊢
  simp only [hq, hr] at h ⊢
  split at h
  · simp only [Res.next.injEq, Prod.mk.injEq] at h ⊢
    exact ⟨by omega, h.2⟩
  · cases h
  · cases h

theorem emap_shift_halt {f Y : Nat} {T : List Bool} (h : emap f (Y, T) = .halt) (a : Nat) :
    emap f (Y + 2 * a, T) = .halt := by
  have hr : (Y + 2 * a) % 2 = Y % 2 := by omega
  unfold emap at h ⊢
  simp only [hr] at h ⊢
  split at h
  · cases h
  · rfl
  · cases h

/-- **`k` epochs see only `Y mod 2^k`.** -/
theorem iter_shift {f Y : Nat} {T : List Bool} (a : Nat) : ∀ (k : Nat) {Y' T'} (b : Nat),
    iter f (Y, T) k = .next (Y', T') → iter f (Y + 2 ^ (k + b) * a, T) k = .next (Y' + 5 ^ k * (2 ^ b * a), T') := by
  intro k
  induction k with
  | zero =>
    intro Y' T' b h
    simp only [iter, Res.next.injEq, Prod.mk.injEq] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    simp
  | succ k ih =>
    intro Y' T' b h
    simp only [iter] at h ⊢
    cases e : iter f (Y, T) k with
    | next y =>
      obtain ⟨m, U⟩ := y
      rw [e] at h
      have h₁ := ih (b + 1) e
      rw [show k + (b + 1) = k + 1 + b by omega] at h₁
      rw [h₁]
      have h₂ := emap_shift h (5 ^ k * (2 ^ b * a))
      rw [show 5 ^ k * (2 ^ (b + 1) * a) = 2 * (5 ^ k * (2 ^ b * a)) by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ b) 2, Nat.mul_assoc, Nat.mul_left_comm]]
      rw [show 5 ^ (k + 1) * (2 ^ b * a) = 5 * (5 ^ k * (2 ^ b * a)) by
        rw [Nat.pow_succ, Nat.mul_comm (5 ^ k) 5, Nat.mul_assoc]]
      exact h₂
    | halt => rw [e] at h; cases h
    | fuel => rw [e] at h; cases h

/-- If a counter halts in epoch `k + 1`, so does every counter `2^(k+1) a` larger, with the same tail. -/
theorem halts_shift {f Y k Y' : Nat} {T T' : List Bool} (hY : 2 ≤ Y) (h : iter f (Y, T) k = .next (Y', T'))
    (h' : emap f (Y', T') = .halt) (a : Nat) : Halts trans (S (Y + 2 ^ (k + 1) * a) T) := by
  refine iter_halt (f := f) (x := (Y + 2 ^ (k + 1) * a, T)) (by simp only; omega) (k := k + 1) ?_
  simp only [iter]
  rw [iter_shift a k 1 h]
  simp only
  rw [show 5 ^ k * (2 ^ 1 * a) = 2 * (5 ^ k * a) by rw [Nat.pow_one, Nat.mul_left_comm]]
  exact emap_shift_halt h' _

theorem iter_add (f : Nat) (x : Nat × List Bool) (i : Nat) : ∀ j y, iter f x i = .next y →
    iter f x (i + j) = iter f y j := by
  intro j
  induction j with
  | zero => intro y h; exact h
  | succ j ih => intro y h; rw [← Nat.add_assoc]; simp only [iter]; rw [ih y h]

/-! ## Epochs by halving -/

/-- `k` epochs, front to back. -/
def loop (f : Nat) : Nat → Nat → List Bool → Option (Nat × List Bool)
  | 0, Y, T => some (Y, T)
  | k + 1, Y, T =>
    match emap f (Y, T) with
    | .next (Y', T') => loop f k Y' T'
    | _ => none

/-- Do `g`, which makes `s` epochs, on `Y` reduced mod `2^s`, and put the rest back on. -/
@[inline] def low (g : Nat → List Bool → Option (Nat × List Bool)) (s Y : Nat) (T : List Bool) :
    Option (Nat × List Bool) :=
  let a := (Y - 2) >>> s
  match g (Y - a <<< s) T with
  | some (Y', T') => some (Y' + 5 ^ s * a, T')
  | none => none

/-- `16 * 2^t` epochs. -/
def fast (f : Nat) : Nat → Nat → List Bool → Option (Nat × List Bool)
  | 0, Y, T => loop f 16 Y T
  | t + 1, Y, T =>
    match low (fast f t) (16 * 2 ^ t) Y T with
    | some (Y', T') => low (fast f t) (16 * 2 ^ t) Y' T'
    | none => none

/-- `g` makes `s` epochs of the epoch map. -/
def Does (f s : Nat) (g : Nat → List Bool → Option (Nat × List Bool)) : Prop :=
  ∀ Y T Y' T', 2 ≤ Y → g Y T = some (Y', T') → iter f (Y, T) s = .next (Y', T')

theorem loop_sound (f : Nat) : ∀ k, Does f k (loop f k) := by
  intro k
  induction k with
  | zero =>
    intro Y T Y' T' _ h
    simp only [loop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | succ k ih =>
    intro Y T Y' T' hY h
    simp only [loop] at h
    split at h
    · next Y₁ T₁ h₁ =>
      have hg := emap_ge h₁
      have h₂ := ih Y₁ T₁ Y' T' (by simp only at hg; omega) h
      rw [Nat.add_comm, iter_add f (Y, T) 1 k (Y₁, T₁) h₁]
      exact h₂
    · cases h

theorem low_sound {f s : Nat} {g : Nat → List Bool → Option (Nat × List Bool)} (hg : Does f s g) :
    Does f s (low g s) := by
  intro Y T Y' T' hY h
  simp only [low] at h
  split at h
  · next Y₁ T₁ hl =>
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.mul_comm] at hl
    have hle := Nat.mul_div_le (Y - 2) (2 ^ s)
    have h₁ := iter_shift ((Y - 2) / 2 ^ s) s 0 (hg _ _ _ _ (by omega) hl)
    rw [Nat.add_zero, Nat.sub_add_cancel (by omega), Nat.pow_zero, Nat.one_mul] at h₁
    rw [h₁, Nat.shiftRight_eq_div_pow]
  · cases h

theorem does_two {f s : Nat} {g : Nat → List Bool → Option (Nat × List Bool)} (hg : Does f s g) :
    Does f (s + s) (fun Y T => match g Y T with | some (Y', T') => g Y' T' | none => none) := by
  intro Y T Y' T' hY h
  simp only at h
  split at h
  · next Y₁ T₁ hl =>
    have h₁ := hg _ _ _ _ hY hl
    have hY₁ := iter_ge (x := (Y, T)) hY h₁
    rw [iter_add f _ s s _ h₁]
    exact hg _ _ _ _ hY₁ h
  · cases h

/-- **`fast` makes `16 * 2^t` epochs.** -/
theorem fast_sound (f : Nat) : ∀ t, Does f (16 * 2 ^ t) (fast f t) := by
  intro t
  induction t with
  | zero => exact loop_sound f 16
  | succ t ih =>
    have := does_two (low_sound ih)
    rw [show 16 * 2 ^ t + 16 * 2 ^ t = 16 * 2 ^ (t + 1) by rw [Nat.pow_succ]; omega] at this
    exact this

/-! ## The time -/

/-- `16 * 2^t` epochs from `(5, T0)` are passed, and the epoch after them takes at least `N` steps. -/
def passes (f t N : Nat) : Bool :=
  match fast f t 5 T0 with
  | some (Y, _) => let j := Y / 2; decide (N ≤ 30 * (j * j))
  | none => false

theorem no_halt_of_fast {f t N : Nat} (h : passes f t N = true) :
    (∃ x, iter f (5, T0) (16 * 2 ^ t) = .next x) ∧ ∃ c, steps N init = some c := by
  unfold passes at h
  split at h
  · next Y T hf =>
    have hN := of_decide_eq_true h
    have h₁ := fast_sound f t 5 T0 Y T (by decide) hf
    refine ⟨⟨_, h₁⟩, ?_⟩
    obtain ⟨b, _, hb⟩ := iter_reach (x := (5, T0)) (by decide) h₁
    obtain ⟨s, hs, hc⟩ := to_wall (Y / 2) (Y % 2) (Nat.mod_lt _ (by decide)) T
    rw [Nat.div_add_mod] at hc
    have h₂ := steps_seq trans (steps_seq trans blank_to_first hb) hc
    obtain ⟨r, hr⟩ : ∃ r, 495 + b + s = N + r := ⟨495 + b + s - N, by omega⟩
    rw [hr] at h₂
    exact TM.steps_le trans h₂
  · cases h

/-! ## Small evaluations, by the kernel -/

def isNext : Res (Nat × List Bool) → Bool
  | .next _ => true
  | _ => false

/-- The first 512 epochs do not halt; with the time of the next one, no halt in the first `10^400` steps. -/
theorem first_epochs : ∃ c, steps (10 ^ 400) init = some c :=
  (no_halt_of_fast (f := 5000) (t := 5) (by decide +kernel)).2


/-- With the real run's own first tail `T0`, every counter `512 + 1024 a` halts (the real one is 5). -/
theorem halts_T0 (a : Nat) : Halts trans (S (512 + 1024 * a) T0) := by
  obtain ⟨y, h1, h2⟩ : ∃ y, iter 5000 (512, T0) 9 = .next y ∧ emap 5000 y = .halt := by
    have h : (match iter 5000 (512, T0) 9 with
        | .next y => match emap 5000 y with | .halt => true | _ => false
        | _ => false) = true := by decide +kernel
    split at h
    · next y hy =>
      split at h
      · next hz => exact ⟨y, hy, hz⟩
      · cases h
    · cases h
  exact halts_shift (by decide) h1 h2 a

end H89641

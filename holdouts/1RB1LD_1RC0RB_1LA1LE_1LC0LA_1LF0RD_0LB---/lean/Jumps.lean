import Tokens

/-!
# Exponential jumps of 1RB1LD_1RC0RB_1LA1LE_1LC0LA_1LF0RD_0LB---

A block of `2 d + 1` ones is a digit `d`.  Each trip of the head to the right applies one fixed map to the word right of
it, whatever is on the left (`Trip`): `d e r` becomes `0^d (e + 1) r`, that is, in cells, `1^(2 d + 1) 0 1^z` becomes
`d` single ones and `1^(z + 2)`.  So `2^d` trips merge `d` into the block behind it (`trips_merge`).

The left tape is a counter driven by the number of trips alone:

* `store`: with `n + 1` ones right of the head, one trip pushes the gap `n`;
* `turn`: with none, one trip sends the head left into the gaps (frame `.l`);
* `clear`: with `3 N` ones, `2^N` trips lead to the `.l` frame with the same `3 N` ones;
* `count_up`: `2^N` trips lower the first gap by 3 and raise `3 N` to `3 N + 3`;
* `count_down`: `2^N` trips lower `3 N + 3` to `3 N` and push a gap 2.

`Reach n f g` says that the machine goes from frame `f` to frame `g` in at least `n` steps, so every statement here also
bounds the time from below.  Hand-written.
-/

namespace H70273

open TM

/-- The machine runs from `f` to `g` in at least `n` steps. -/
def Reach (n : Nat) (f g : Fr) : Prop := ∃ t, n ≤ t ∧ steps t f.cfg = some g.cfg

theorem Reach.refl (f : Fr) : Reach 0 f f := ⟨0, Nat.le_refl 0, rfl⟩

theorem Reach.trans {a b : Nat} {f g h : Fr} (h₁ : Reach a f g) (h₂ : Reach b g h) : Reach (a + b) f h := by
  obtain ⟨s, hs, h1⟩ := h₁
  obtain ⟨t, ht, h2⟩ := h₂
  exact ⟨s + t, by omega, steps_seq _ h1 h2⟩

theorem Reach.mono {a b : Nat} {f g : Fr} (h : Reach a f g) (hb : b ≤ a) : Reach b f g := by
  obtain ⟨t, ht, h1⟩ := h
  exact ⟨t, Nat.le_trans hb ht, h1⟩

theorem Reach.of_step {f g : Fr} {n : Nat} (h : mstep f = some (g, n)) : Reach 1 f g :=
  ⟨n + 1, by omega, mstep_sound h⟩

/-- One rule in front of a run. -/
theorem Reach.head {f g h : Fr} {n a : Nat} (h₁ : mstep f = some (g, n)) (h₂ : Reach a g h) : Reach a f h :=
  ((Reach.of_step h₁).trans h₂).mono (by omega)

/-- `n` copies of the block of one 1 (the digit 0). -/
abbrev ones (n : Nat) (R : List Nat) : List Nat := List.replicate n 1 ++ R

abbrev zeros (n : Nat) (L : List Nat) : List Nat := List.replicate n 0 ++ L

/-- What one trip does to the word right of the head.  The block `z` need not be a digit. -/
inductive Trip : List Nat → List Nat → Prop
  | mk (d z : Nat) (r : List Nat) : Trip ((2 * d + 1) :: z :: r) (ones d ((z + 2) :: r))

/-- `n` trips. -/
inductive Trips : Nat → List Nat → List Nat → Prop
  | zero (U : List Nat) : Trips 0 U U
  | succ {n : Nat} {U V W : List Nat} : Trip U V → Trips n V W → Trips (n + 1) U W

theorem Trips.add {m n : Nat} {U V W : List Nat} (h₁ : Trips m U V) (h₂ : Trips n V W) : Trips (m + n) U W := by
  induction h₁ with
  | zero U => rwa [Nat.zero_add]
  | succ h _ ih => rw [Nat.add_right_comm]; exact .succ h (ih h₂)

theorem Trips.split : ∀ (m : Nat) {n : Nat} {U W : List Nat}, Trips (m + n) U W → ∃ V, Trips m U V ∧ Trips n V W
  | 0, n, U, W, h => ⟨U, .zero U, by rwa [Nat.zero_add] at h⟩
  | m + 1, n, U, W, h => by
    rw [Nat.add_right_comm] at h
    cases h with
    | succ h₁ h₂ =>
      obtain ⟨V, h3, h4⟩ := Trips.split m h₂
      exact ⟨V, .succ h₁ h3, h4⟩

theorem Trips.cast {m n : Nat} {U V : List Nat} (h : Trips m U V) (e : m = n) : Trips n U V := e ▸ h

theorem Trips.one {U V : List Nat} (h : Trip U V) : Trips 1 U V := .succ h (.zero V)

theorem pow_pos2 (a : Nat) : 1 ≤ 2 ^ a := Nat.two_pow_pos a

theorem ones_snoc (d : Nat) (R : List Nat) : ones d (1 :: R) = ones (d + 1) R := by
  show List.replicate d 1 ++ ([1] ++ R) = _
  rw [← List.append_assoc, ← List.replicate_succ']

/-! ## The word -/

/-- Digits 0 merge into the digit before them, given the merging law for small digits. -/
theorem trips_zeros : ∀ (j i : Nat) (R : List Nat),
    (∀ i' z r, i' < i + j → Trips (2 ^ i') ((2 * i' + 1) :: z :: r) ((2 * i' + 2 + z) :: r)) →
    Trips (2 ^ (i + j) - 2 ^ i) ((2 * i + 1) :: ones j R) ((2 * (i + j) + 1) :: R)
  | 0, i, R, _ => (Trips.zero _).cast (by simp)
  | j + 1, i, R, h => by
    have h1 := h i 1 (ones j R) (by omega)
    have h2 := trips_zeros j (i + 1) R (fun i' z r hi => h i' z r (by omega))
    have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (i + 1) ≤ 2 ^ (i + 1 + j) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 i
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact (h1.add h2).cast (by omega)

/-- `2^d` trips merge the digit `d` into the block behind it, whatever it is. -/
theorem trips_merge (d z : Nat) (r : List Nat) :
    Trips (2 ^ d) ((2 * d + 1) :: z :: r) ((2 * d + 2 + z) :: r) := by
  induction d using Nat.strongRecOn generalizing z r with
  | ind d ih =>
    cases d with
    | zero =>
      have h := Trip.mk 0 z r
      have e1 : ones 0 ((z + 2) :: r) = (2 * 0 + 2 + z) :: r := by
        rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm z 2]; rfl
      rw [e1] at h
      exact Trips.one h
    | succ d =>
      have h1 := Trip.mk (d + 1) z r
      have h2 := trips_zeros d 0 ((z + 2) :: r) (fun i z r hi => ih i (by omega) z r)
      have h3 := ih d (by omega) (z + 2) r
      rw [Nat.zero_add] at h2
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have := pow_pos2 d
      rw [show 2 * (d + 1) + 2 + z = 2 * d + 2 + (z + 2) by omega]
      exact (Trips.succ h1 (h2.add h3)).cast (by simp; omega)

/-! ## The left tape -/

/-- The way back over `2 d + 2` ones that end at zeros. -/
theorem back_store (n : Nat) (L : List Nat) : ∀ (d k : Nat) (R : List Nat),
    Reach 1 (.l (zeros (2 * d + 1) ((n + 1) :: L)) k R) (.a (n :: L) 0 (ones d ((k + 1) :: R)))
  | 0, k, R => .of_step rfl
  | d + 1, k, R => by
    have h := back_store n L d 0 ((k + 1) :: R)
    rw [Nat.zero_add, ones_snoc] at h
    exact Reach.head (g := .l (zeros (2 * d + 1) ((n + 1) :: L)) 0 ((k + 1) :: R)) rfl h

/-- The way back over `2 d + 3` ones that end at the first gap. -/
theorem back_turn (L : List Nat) : ∀ (d k : Nat) (R : List Nat),
    Reach 1 (.l (zeros (2 * d + 1) (0 :: L)) k R) (.l L 0 (ones d ((k + 1) :: R)))
  | 0, k, R => .of_step rfl
  | d + 1, k, R => by
    have h := back_turn L d 0 ((k + 1) :: R)
    rw [Nat.zero_add, ones_snoc] at h
    exact Reach.head (g := .l (zeros (2 * d + 1) (0 :: L)) 0 ((k + 1) :: R)) rfl h

theorem store {U V : List Nat} (h : Trip U V) (n : Nat) (L : List Nat) :
    Reach 1 (.a L (n + 1) U) (.a (n :: L) 0 V) := by
  cases h with
  | mk d z r =>
    have h1 := back_store n L d (1 + z) r
    rw [show 1 + z + 1 = z + 2 by omega] at h1
    exact Reach.head (g := .l (zeros (2 * d + 1) ((n + 1) :: L)) (1 + z) r) rfl h1

theorem turn {U V : List Nat} (h : Trip U V) (L : List Nat) : Reach 1 (.a L 0 U) (.l L 0 V) := by
  cases h with
  | mk d z r =>
    have h1 := back_turn L d (1 + z) r
    rw [show 1 + z + 1 = z + 2 by omega] at h1
    exact Reach.head (g := .l (zeros (2 * d + 1) (0 :: L)) (1 + z) r) rfl h1

/-- `3 N` ones count down to the gaps below them. -/
def Clear (N : Nat) : Prop := ∀ (M U V : List Nat), Trips (2 ^ N) U V →
  Reach (2 ^ N) (.a M (3 * N) U) (.l M (3 * N) V)

theorem climb : ∀ (m N g : Nat) (M U V : List Nat), (∀ j, j < N + m → Clear j) →
    Trips (2 ^ (N + m) - 2 ^ N) U V →
    Reach (2 ^ (N + m) - 2 ^ N) (.a ((g + 3 * m) :: M) (3 * N) U) (.a (g :: M) (3 * (N + m)) V)
  | 0, N, g, M, U, V, _, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, N, g, M, U, V, hE, h => by
    have hp : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (N + 1) ≤ 2 ^ (N + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 N
    rw [show N + (m + 1) = N + 1 + m by omega] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ N) (n := 2 ^ (N + 1 + m) - 2 ^ (N + 1)) (h.cast (by omega))
    have h3 := hE N (by omega) ((g + 3 * m + 3) :: M) U W h1
    have h4 : Reach 1 (.l ((g + 3 * m + 3) :: M) (3 * N) W) (.a ((g + 3 * m) :: M) (3 * (N + 1)) W) := .of_step rfl
    have h5 := climb m (N + 1) g M W V (fun j hj => hE j (by omega)) h2
    exact ((h3.trans h4).trans h5).mono (by omega)

theorem down_of (N : Nat) (hE : ∀ j, j < N → Clear j) (M U V : List Nat) (h : Trips (2 ^ N) U V) :
    Reach (2 ^ N) (.a M (3 * N + 3) U) (.a (2 :: M) (3 * N) V) := by
  have hp := pow_pos2 N
  obtain ⟨W, h1, h2⟩ := Trips.split 1 (n := 2 ^ (0 + N) - 2 ^ 0) (h.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h3 := store t (3 * N + 2) M
    have h4 := climb N 0 2 M W V (fun j hj => hE j (by omega)) h2
    rw [Nat.zero_add, Nat.add_comm 2] at h4
    exact (h3.trans h4).mono (by simp; omega)

theorem clear (N : Nat) : Clear N := by
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro M U V h
    cases N with
    | zero =>
      have h : Trips 1 U V := h
      cases h with
      | succ t z => cases z; exact turn t M
    | succ N =>
      have hp : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by rw [Nat.pow_succ]; omega
      obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ N) (h.cast hp)
      have h3 := down_of N (fun j hj => ih j (by omega)) M U W h1
      have h4 := ih N (by omega) (2 :: M) W V h2
      have h5 : Reach 1 (.l (2 :: M) (3 * N) V) (enter (0 :: M) (3 * N + 3) V) := .of_step rfl
      exact ((h3.trans h4).trans h5).mono (by omega)

/-- `count_down`: `3 N + 3` ones become `3 N` ones above a new gap 2. -/
theorem count_down (N : Nat) (M U V : List Nat) (h : Trips (2 ^ N) U V) :
    Reach (2 ^ N) (.a M (3 * N + 3) U) (.a (2 :: M) (3 * N) V) :=
  down_of N (fun j _ => clear j) M U V h

/-- `count_up`, `m` times. -/
theorem count_up (m N g : Nat) (M U V : List Nat) (h : Trips (2 ^ (N + m) - 2 ^ N) U V) :
    Reach (2 ^ (N + m) - 2 ^ N) (.a ((g + 3 * m) :: M) (3 * N) U) (.a (g :: M) (3 * (N + m)) V) :=
  climb m N g M U V (fun j _ => clear j) h

end H70273

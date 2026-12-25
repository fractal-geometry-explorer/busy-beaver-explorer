import Tokens

/-!
# Exponential jumps of 1RB1LE_1LC0LF_1LA1RD_1LB0RD_0LC0LA_---1RA

A block of `4 d + 1` ones is a digit `d`.  Away from the far end of the tape the word right of the head is a word of
digits, and one trip of the head over it and back applies one fixed map to it (`Trip`):

* `trip_zero`: `d 0 e r` becomes `0^(2 d) (e + 1) r`, and `e` may be any block (it grows by 4);
* `trip_succ`: `d (c + 1) s` becomes `0^(2 d + 1) (c + 1) s'`, where `s'` is `s` after `2^c` trips.

So trips merge digits in a number that is a power of 2, whatever stands behind them:

* `trips_merge`: `2^d` trips turn `d 0 e r` into `(d + e + 1) r`, and again `e` may be any block;
* `trips_pass`: `2^d` trips turn `d (c + 1) s` into `d (c + 1) s'`, where `s'` is `s` after `2^c` trips.

With these the counter left of the word can be advanced through exponentially many steps at once:

* `count_up`: the first gap falls by 4, the first digit goes from `b + 1` to `b + 2`, the word behind makes `2^b` trips;
* `count_down`: the first digit goes from `a + 2` to `a + 1`, a gap 3 is pushed, the word behind makes `2^a` trips.

`Reach n f g` says that the machine goes from frame `f` to frame `g` in at least `n` steps, so every statement here also
bounds the time from below.  Hand-written.
-/

namespace H5088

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

/-- One trip over the word `U` and back, above any left tape, turns it into `V`. -/
def Trip (U V : List Nat) : Prop := ∀ L, Reach 1 (.a L (3 + hd U) U.tail) (.e L 1 (1 :: V))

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

/-- `n` copies of the block of one 1 (the digit 0). -/
abbrev ones (n : Nat) (R : List Nat) : List Nat := List.replicate n 1 ++ R

abbrev zeros (n : Nat) (L : List Nat) : List Nat := List.replicate n 0 ++ L

/-- A reads ones as gaps 0. -/
theorem fill : ∀ (p : Nat) (L R : List Nat), Reach 0 (.a L p R) (.a (zeros p L) 0 R)
  | 0, L, R => .refl _
  | p + 1, L, R => by
    refine Reach.head (g := .a (0 :: L) p R) rfl ?_
    have h := fill p (0 :: L) R
    have e : zeros p (0 :: L) = zeros (p + 1) L := by
      show List.replicate p 0 ++ ([0] ++ L) = _
      rw [← List.append_assoc, ← List.replicate_succ']
    rwa [e] at h

/-- E moves left over pairs of gaps 0 and leaves digits 0. -/
theorem unfill : ∀ (j : Nat) (L R : List Nat),
    Reach 0 (.e (zeros (2 * j) L) 1 R) (.e L 1 (ones j R))
  | 0, L, R => .refl _
  | j + 1, L, R => by
    refine Reach.head (g := .e (zeros (2 * j) L) 1 (1 :: R)) (by
      show mstep (.e (zeros (2 * j + 2) L) 1 R) = _
      rfl) ?_
    have h := unfill j L (1 :: R)
    have e : ones j (1 :: R) = ones (j + 1) R := by
      show List.replicate j 1 ++ ([1] ++ R) = _
      rw [← List.append_assoc, ← List.replicate_succ']
    rwa [e] at h

theorem unfill' (j k : Nat) (L R : List Nat) :
    Reach 0 (.e (zeros (2 * j + 2) L) k R) (.e L 1 (ones j (k :: R))) :=
  Reach.head (g := .e (zeros (2 * j) L) 1 (k :: R)) rfl (unfill j L (k :: R))

/-- The digit 0 in second place; the block `z` behind it need not be a digit. -/
theorem trip_zero (d z : Nat) (r : List Nat) :
    Trip ((4 * d + 1) :: 1 :: z :: r) (ones (2 * d) ((z + 4) :: r)) := by
  intro L
  have h1 := fill (3 + (4 * d + 1)) L (1 :: z :: r)
  have e1 : 3 + (4 * d + 1) = 2 * (2 * d + 1) + 2 := by omega
  have h2 : Reach 1 (.a (zeros (3 + (4 * d + 1)) L) 0 (1 :: z :: r))
      (.e (zeros (3 + (4 * d + 1)) L) (4 + z) r) := .of_step rfl
  have h3 := unfill' (2 * d + 1) (4 + z) L r
  rw [← e1, Nat.add_comm 4 z] at h3
  rw [Nat.add_comm 4 z] at h2
  exact ((h1.trans h2).trans h3).mono (by omega)

/-- E on a gap of at least 4 below the word: the first digit goes up by one. -/
theorem hop (g b : Nat) (M U : List Nat) :
    Reach 0 (.e ((g + 4) :: M) 1 ((4 * b + 1) :: U)) (.a (g :: M) 0 ((4 * b + 5) :: U)) := by
  refine Reach.head (g := .a ((g + 1) :: M) 1 (1 :: (4 * b + 1) :: U)) rfl ?_
  refine Reach.head (g := .a (0 :: (g + 1) :: M) 0 (1 :: (4 * b + 1) :: U)) rfl ?_
  refine Reach.head (g := .e (0 :: (g + 1) :: M) (4 + (4 * b + 1)) U) rfl ?_
  rw [show 4 + (4 * b + 1) = 4 * b + 5 by omega]
  exact Reach.head rfl (.refl _)

/-- E on a gap 3: the gap is used up and the first digit goes up by one. -/
theorem hop3 (b : Nat) (M U : List Nat) :
    Reach 0 (.e (3 :: M) 1 ((4 * b + 1) :: U)) (.e M 1 ((4 * b + 5) :: U)) := by
  refine Reach.head (g := .a (0 :: M) 1 (1 :: (4 * b + 1) :: U)) rfl ?_
  refine Reach.head (g := .a (0 :: 0 :: M) 0 (1 :: (4 * b + 1) :: U)) rfl ?_
  refine Reach.head (g := .e (0 :: 0 :: M) (4 + (4 * b + 1)) U) rfl ?_
  rw [show 4 + (4 * b + 1) = 4 * b + 5 by omega]
  exact Reach.head rfl (.refl _)

theorem pow_pos2 (a : Nat) : 1 ≤ 2 ^ a := Nat.two_pow_pos a

/-- A digit `a + 1` counts down to the gap below it: `2^a` trips of the word behind. -/
def Exit (a : Nat) : Prop := ∀ (M U V : List Nat), Trips (2 ^ a) U V →
  Reach (2 ^ a) (.a M 0 ((4 * a + 5) :: U)) (.e M 1 ((4 * a + 5) :: V))

/-- Count up `m` times, while the first gap stays at least 3. -/
theorem climb : ∀ (m b g : Nat) (M U V : List Nat), (∀ j, j < b + m → Exit j) →
    Trips (2 ^ (b + m) - 2 ^ b) U V →
    Reach (2 ^ (b + m) - 2 ^ b) (.a ((g + 4 * m) :: M) 0 ((4 * b + 5) :: U)) (.a (g :: M) 0 ((4 * (b + m) + 5) :: V))
  | 0, b, g, M, U, V, _, h => by
    have h : Trips 0 U V := h.cast (by simp)
    cases h
    exact (Reach.refl _).mono (by simp)
  | m + 1, b, g, M, U, V, hE, h => by
    have hp : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (b + 1) ≤ 2 ^ (b + 1 + m) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 b
    have e : b + (m + 1) = b + 1 + m := by omega
    rw [e] at h ⊢
    obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ b) (n := 2 ^ (b + 1 + m) - 2 ^ (b + 1)) (h.cast (by omega))
    have h3 := hE b (by omega) ((g + 4 * m + 4) :: M) U W h1
    have h4 := hop (g + 4 * m) (b + 1) M W
    have h5 := climb m (b + 1) g M W V (fun j hj => hE j (by omega)) h2
    exact ((h3.trans h4).trans h5).mono (by omega)

/-- One digit down: a gap 3 is pushed. -/
theorem down_of (a : Nat) (hE : ∀ j, j < a → Exit j) (M U V : List Nat) (h : Trips (2 ^ a) U V) :
    Reach (2 ^ a) (.a M 0 ((4 * a + 9) :: U)) (.a (3 :: M) 0 ((4 * a + 5) :: V)) := by
  have hp := pow_pos2 a
  obtain ⟨W, h1, h2⟩ := Trips.split 1 (n := 2 ^ (0 + a) - 2 ^ 0) (h.cast (by simp; omega))
  cases h1 with
  | succ t z =>
    cases z
    have h3 := t ((4 * a + 7) :: M)
    have h4 := hop (3 + 4 * a) 0 M W
    rw [show 3 + 4 * a + 4 = 4 * a + 7 by omega] at h4
    have h5 := climb a 0 3 M W V (fun j hj => hE j (by omega)) h2
    rw [Nat.zero_add] at h5
    exact Reach.head (g := .a ((4 * a + 7) :: M) (3 + hd U) U.tail) rfl
      (((h3.trans h4).trans h5).mono (by simp; omega))

theorem exit (a : Nat) : Exit a := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro M U V h
    cases a with
    | zero =>
      have h : Trips 1 U V := h
      cases h with
      | succ t z =>
        cases z
        exact Reach.head (g := .a (3 :: M) (3 + hd U) U.tail) rfl (((t (3 :: M)).trans (hop3 0 M V)).mono (by simp))
    | succ a =>
      have hp : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ]; omega
      obtain ⟨W, h1, h2⟩ := Trips.split (2 ^ a) (h.cast hp)
      have h3 := down_of a (fun j hj => ih j (by omega)) M U W h1
      have h4 := ih a (by omega) (3 :: M) W V h2
      exact ((h3.trans h4).trans (hop3 (a + 1) M V)).mono (by omega)

/-- `count_down`: from the digit `a + 2` to `a + 1`, with a new gap 3. -/
theorem count_down (a : Nat) (M U V : List Nat) (h : Trips (2 ^ a) U V) :
    Reach (2 ^ a) (.a M 0 ((4 * a + 9) :: U)) (.a (3 :: M) 0 ((4 * a + 5) :: V)) :=
  down_of a (fun j _ => exit j) M U V h

/-- `count_up`, `m` times. -/
theorem count_up (m b g : Nat) (M U V : List Nat) (h : Trips (2 ^ (b + m) - 2 ^ b) U V) :
    Reach (2 ^ (b + m) - 2 ^ b) (.a ((g + 4 * m) :: M) 0 ((4 * b + 5) :: U)) (.a (g :: M) 0 ((4 * (b + m) + 5) :: V)) :=
  climb m b g M U V (fun j _ => exit j) h

/-- A digit `c + 1` in second place. -/
theorem trip_succ (d c : Nat) (s s' : List Nat) (h : Trips (2 ^ c) s s') :
    Trip ((4 * d + 1) :: (4 * c + 5) :: s) (ones (2 * d + 1) ((4 * c + 5) :: s')) := by
  intro L
  have h1 := fill (3 + (4 * d + 1)) L ((4 * c + 5) :: s)
  have h2 := exit c (zeros (3 + (4 * d + 1)) L) s s' h
  have h3 := unfill (2 * d + 2) L ((4 * c + 5) :: s')
  rw [show 2 * (2 * d + 2) = 3 + (4 * d + 1) by omega] at h3
  exact ((h1.trans h2).trans h3).mono (by have := pow_pos2 c; omega)

/-- Pairs of digits 0 merge into the digit before them, given the merging law for small digits. -/
theorem trips_pairs : ∀ (j i : Nat) (R : List Nat),
    (∀ i' z r, i' < i + j → Trips (2 ^ i') ((4 * i' + 1) :: 1 :: z :: r) ((4 * i' + 4 + z) :: r)) →
    Trips (2 ^ (i + j) - 2 ^ i) ((4 * i + 1) :: ones (2 * j) R) ((4 * (i + j) + 1) :: R)
  | 0, i, R, _ => (Trips.zero _).cast (by simp)
  | j + 1, i, R, h => by
    have h1 := h i 1 (ones (2 * j) R) (by omega)
    have h2 := trips_pairs j (i + 1) R (fun i' z r hi => h i' z r (by omega))
    have hp : 2 ^ (i + 1) = 2 ^ i + 2 ^ i := by rw [Nat.pow_succ]; omega
    have hle : 2 ^ (i + 1) ≤ 2 ^ (i + 1 + j) := Nat.pow_le_pow_right (by omega) (by omega)
    have := pow_pos2 i
    rw [show i + (j + 1) = i + 1 + j by omega]
    exact (h1.add h2).cast (by omega)

/-- `2^d` trips merge `d 0` into the block behind them, whatever it is. -/
theorem trips_merge (d z : Nat) (r : List Nat) :
    Trips (2 ^ d) ((4 * d + 1) :: 1 :: z :: r) ((4 * d + 4 + z) :: r) := by
  induction d using Nat.strongRecOn generalizing z r with
  | ind d ih =>
    cases d with
    | zero =>
      have h := trip_zero 0 z r
      have e1 : ones (2 * 0) ((z + 4) :: r) = (4 * 0 + 4 + z) :: r := by
        rw [Nat.mul_zero, Nat.zero_add, Nat.add_comm z 4]; rfl
      rw [e1] at h
      exact Trips.one h
    | succ d =>
      have h1 := trip_zero (d + 1) z r
      have h2 := trips_pairs d 0 (1 :: (z + 4) :: r) (fun i z r hi => ih i (by omega) z r)
      have h3 := ih d (by omega) (z + 4) r
      rw [Nat.zero_add] at h2
      have e1 : ones (2 * (d + 1)) ((z + 4) :: r) = (4 * 0 + 1) :: ones (2 * d) (1 :: (z + 4) :: r) := by
        show List.replicate (2 * d + 1 + 1) 1 ++ _ = [1] ++ (List.replicate (2 * d) 1 ++ ([1] ++ _))
        rw [← List.append_assoc, ← List.append_assoc, List.replicate_succ, List.replicate_succ']
        rfl
      rw [e1] at h1
      have hp : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
      have := pow_pos2 d
      rw [show 4 * (d + 1) + 4 + z = 4 * d + 4 + (z + 4) by omega]
      exact (Trips.succ h1 (h2.add h3)).cast (by simp; omega)

/-- `2^d` trips over `d (c + 1) s` are `2^c` trips over `s`. -/
theorem trips_pass (d c : Nat) (s s' : List Nat) (h : Trips (2 ^ c) s s') :
    Trips (2 ^ d) ((4 * d + 1) :: (4 * c + 5) :: s) ((4 * d + 1) :: (4 * c + 5) :: s') := by
  have h1 := trip_succ d c s s' h
  have h2 := trips_pairs d 0 ((4 * c + 5) :: s') (fun i z r _ => trips_merge i z r)
  rw [Nat.zero_add] at h2
  exact (Trips.succ h1 h2).cast (by have := pow_pos2 d; simp; omega)

end H5088

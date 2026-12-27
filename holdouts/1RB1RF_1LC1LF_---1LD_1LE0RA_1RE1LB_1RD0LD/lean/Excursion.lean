import StackMap

/-!
# Whole blocks at once: the excursions, the ones that reset and the ones that halt

`Go t s s'` : the map of `StackMap.lean` goes from `s` to `s'` in `t` moves or more.  `ones a R` is a block of `a` digits
`110` in front of `R`.  Between two turns the head crosses such blocks (`c_run`, `b_run`), and a wall 2 in front of a
block eats it: one digit of the block costs four digits on the other side and gives five (`eat`).  When nothing is left
on the other side, a digit gives three (`walk`; this is the marker rule of `Phase.lean`).

`carry_reset` : the excursion from `2^(4b+3) 1 2^b 1` ends in a full reset, for every b.
`mark_even`, `mark_odd` : the excursions that run into a digit 3 at exactly the wrong distance halt, for every size.
-/

set_option autoImplicit false

namespace H25899

open TM

theorem orbit_add (s : S) (n m : Nat) : orbit next s (n + m) = (orbit next s n).bind (fun t => orbit next t m) := by
  induction m with
  | zero => cases h : orbit next s n <;> simp [orbit]
  | succ m ih =>
    rw [← Nat.add_assoc]
    simp only [orbit, ih]
    cases orbit next s n <;> rfl

/-- `t` moves of the map or more lead from `s` to `s'`. -/
def Go (t : Nat) (s s' : S) : Prop := ∃ n, t ≤ n ∧ orbit next s n = some s'

theorem Go.refl (s : S) : Go 0 s s := ⟨0, Nat.le_refl _, rfl⟩

theorem Go.one {s s' : S} (h : next s = some s') : Go 1 s s' := ⟨1, Nat.le_refl _, h⟩

theorem Go.run {n : Nat} {s s' : S} (h : orbit next s n = some s') : Go n s s' := ⟨n, Nat.le_refl _, h⟩

theorem Go.trans {t u : Nat} {a b c : S} (h₁ : Go t a b) (h₂ : Go u b c) : Go (t + u) a c := by
  obtain ⟨n, hn, h⟩ := h₁
  obtain ⟨m, hm, k⟩ := h₂
  exact ⟨n + m, by omega, by rw [orbit_add, h]; exact k⟩

theorem Go.weaken {t u : Nat} {a b : S} (h : Go t a b) (hu : u ≤ t) : Go u a b := by
  obtain ⟨n, hn, h⟩ := h
  exact ⟨n, by omega, h⟩

/-- From `s` the map stops. -/
def Stops (s : S) : Prop := ∃ n, orbit next s n = none

theorem Stops.pre {t : Nat} {a b : S} (h : Go t a b) (hb : Stops b) : Stops a := by
  obtain ⟨n, _, h⟩ := h
  obtain ⟨m, hm⟩ := hb
  exact ⟨n + m, by rw [orbit_add, h]; exact hm⟩

/-- A block of `a` digits `110`. -/
def ones (a : Nat) (R : List Nat) : List Nat := List.replicate a 1 ++ R

@[simp] theorem ones_zero (R : List Nat) : ones 0 R = R := rfl
theorem ones_succ (a : Nat) (R : List Nat) : ones (a + 1) R = 1 :: ones a R := rfl
theorem ones_add (a b : Nat) (R : List Nat) : ones a (ones b R) = ones (a + b) R := by
  simp only [ones, ← List.append_assoc, List.replicate_append_replicate]
theorem ones_far (a : Nat) (R : List Nat) : ones a (1 :: R) = ones (a + 1) R := ones_add a 1 R

/-- What a side looks like after the head has moved a block of `a` digits to it. -/
def seat : Nat → List Nat → List Nat
  | 0, R => R
  | a + 1, R => 0 :: ones a (bump R)

theorem bump_seat (a : Nat) (R : List Nat) : bump (seat a R) = ones a (bump R) := by cases a <;> rfl
theorem seat_step (a : Nat) (R : List Nat) : 0 :: bump (seat a R) = seat (a + 1) R := by rw [bump_seat]; rfl

theorem c_run' (a j : Nat) (W R : List Nat) : Go a (.C, ones a W, seat j R) (.C, W, seat (a + j) R) := by
  induction a generalizing j with
  | zero => rw [Nat.zero_add]; exact Go.refl _
  | succ a ih =>
    have h : next (.C, ones (a + 1) W, seat j R) = some (.C, ones a W, seat (j + 1) R) := by
      rw [← seat_step]; rfl
    rw [show a + 1 + j = a + (j + 1) by omega, Nat.add_comm a 1]
    exact (Go.one (by rw [Nat.add_comm 1 a]; exact h)).trans (ih (j + 1))

/-- The head carries a block to the growing side. -/
theorem c_run (a : Nat) (W R : List Nat) : Go a (.C, ones a W, R) (.C, W, seat a R) := c_run' a 0 W R

theorem b_run' (a j : Nat) (L R : List Nat) : Go a (.B, seat j L, ones a R) (.B, seat (a + j) L, R) := by
  induction a generalizing j with
  | zero => rw [Nat.zero_add]; exact Go.refl _
  | succ a ih =>
    have h : next (.B, seat j L, ones (a + 1) R) = some (.B, seat (j + 1) L, ones a R) := by
      rw [← seat_step]; rfl
    rw [show a + 1 + j = a + (j + 1) by omega, Nat.add_comm a 1]
    exact (Go.one (by rw [Nat.add_comm 1 a]; exact h)).trans (ih (j + 1))

/-- The head carries a block back. -/
theorem b_run (a : Nat) (L R : List Nat) : Go a (.B, L, ones a R) (.B, seat a L, R) := b_run' a 0 L R

/-! ## The way back, by what stands behind the block -/

theorem back_on (a : Nat) (L R : List Nat) :
    Go (a + 3) (.B, L, ones a (2 :: 1 :: R)) (.C, ones (a + 2) (bump L), R) := by
  have h : Go 3 (.B, seat a L, 2 :: 1 :: R) (.C, 1 :: 1 :: bump (seat a L), R) := Go.run rfl
  rw [bump_seat] at h
  exact (b_run a L _).trans h

theorem back_end (a : Nat) (L : List Nat) : Go (a + 2) (.B, L, ones a [0]) (.C, ones (a + 1) (bump L), []) := by
  have h : Go 2 (.B, seat a L, [0]) (.C, 1 :: bump (seat a L), []) := Go.run rfl
  rw [bump_seat] at h
  exact (b_run a L _).trans h

theorem back_nil (a : Nat) (L : List Nat) : Go (a + 1) (.B, L, ones a []) (.C, ones a (bump L), []) := by
  have h : Go 1 (.B, seat a L, []) (.C, bump (seat a L), []) := Go.run rfl
  rw [bump_seat] at h
  exact (b_run a L _).trans h

/-- The block is followed by a lone digit 3 at the end of the tape: the machine halts. -/
theorem back_halt (a : Nat) (L : List Nat) : Stops (.B, L, ones a [2]) :=
  Stops.pre (b_run a L _) ⟨3, rfl⟩

theorem back_halt' (a : Nat) (L : List Nat) : Stops (.B, L, ones a [2, 2, 0]) :=
  Stops.pre (b_run a L _) ⟨6, rfl⟩

/-! ## A wall that eats a block -/

/-- The head at the turn: a block of `a` digits behind it, then `W`. -/
theorem turn2 (a : Nat) (c : Nat) (W R : List Nat) :
    Go (a + 1) (.C, ones a (2 :: c :: W), R) (.B, (c + 3) :: W, ones a (bump R)) :=
  (c_run a _ R).trans (Go.one (by rw [← bump_seat]; rfl))

theorem turn3 (a : Nat) (m : Nat) (W R : List Nat) :
    Go (a + 1) (.C, ones a ((m + 3) :: W), R) (.B, 0 :: m :: W, ones a (bump R)) :=
  (c_run a _ R).trans (Go.one (by rw [← bump_seat]; rfl))

/-- A wall 2 takes the digit `c` behind it into itself. -/
theorem eat2 (a c : Nat) (W R : List Nat) :
    Go (2 * a + 4) (.C, ones a (2 :: c :: W), 1 :: 1 :: R) (.C, ones (a + 2) ((c + 4) :: W), R) :=
  ((turn2 a c W _).trans (back_on a _ R)).weaken (by omega)

/-- A wall of 3 or more loses 3. -/
theorem eat3 (a m : Nat) (W R : List Nat) :
    Go (2 * a + 4) (.C, ones a ((m + 3) :: W), 1 :: 1 :: R) (.C, ones (a + 3) (m :: W), R) := by
  have h := (turn3 a m W (1 :: 1 :: R)).trans (back_on a _ R)
  rw [show ones (a + 2) (bump (0 :: m :: W)) = ones (a + 3) (m :: W) from ones_far _ _] at h
  exact h.weaken (by omega)

/-- **The excursion's rule.**  A wall eats `k` digits in front of it, four for each on the other side, and leaves five. -/
theorem eat (k a : Nat) (W R : List Nat) :
    Go (4 * a * k + 10 * k * (k - 1)) (.C, ones a (2 :: ones k W), ones (4 * k) R) (.C, ones (a + 5 * k) (2 :: W), R) := by
  induction k generalizing a with
  | zero => simpa using Go.refl _
  | succ k ih =>
    have h₁ := eat2 a 1 (ones k W) (1 :: 1 :: ones (4 * k) R)
    have h₂ := eat3 (a + 2) 2 (ones k W) (ones (4 * k) R)
    have h₃ := ih (a + 5)
    have h := (h₁.trans h₂).trans h₃
    rw [show 4 * (k + 1) = 4 * k + 1 + 1 + 1 + 1 by omega, show a + 5 * (k + 1) = a + 5 + 5 * k by omega]
    refine h.weaken ?_
    cases k with
    | zero => simp; omega
    | succ j =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      have : 10 * j * j = 10 * j * j := rfl
      omega

/-- With nothing on the other side, a digit gives three. -/
theorem walk (k a : Nat) (W : List Nat) :
    Go (4 * a * k + 6 * k * (k - 1)) (.C, ones a (2 :: ones k W), []) (.C, ones (a + 3 * k) (2 :: W), []) := by
  induction k generalizing a with
  | zero => simpa using Go.refl _
  | succ k ih =>
    have h₁ := (turn2 a 1 (ones k W) []).trans (back_end a _)
    have h₂ := (turn3 (a + 1) 2 (ones k W) []).trans (back_end (a + 1) _)
    rw [show ones (a + 1 + 1) (bump (0 :: 2 :: ones k W)) = ones (a + 3) (2 :: ones k W) from ones_far _ _] at h₂
    have h := (h₁.trans h₂).trans (ih (a + 3))
    rw [show a + 3 * (k + 1) = a + 3 + 3 * k by omega]
    refine h.weaken ?_
    cases k with
    | zero => simp; omega
    | succ j =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one]
      omega

/-- A wall that is used up turns the block behind the head round: the next wall is a 2 again. -/
theorem reflect (a c : Nat) (W R : List Nat) :
    Go (a + 3) (.C, ones (a + 1) (0 :: c :: W), R) (.C, 2 :: c :: W, ones a (bump R)) := by
  have h : Go 2 (.C, 0 :: c :: W, seat (a + 1) R) (.C, 2 :: c :: W, ones a (bump R)) := Go.run rfl
  exact (c_run (a + 1) _ R).trans h

/-! ## Excursions of every size -/

/-- Eat as many digits as the other side pays for. -/
theorem eat_all (k y : Nat) (h : k < y) (L R : List Nat) :
    ∃ t, Go t (.C, 2 :: ones y L, ones (4 * k) R) (.C, ones (5 * k) (2 :: 1 :: ones (y - k - 1) L), R) := by
  have h' := eat k 0 (1 :: ones (y - k - 1) L) R
  rw [show ones k (1 :: ones (y - k - 1) L) = ones y L by
    rw [ones_far, ones_add]; congr 1; omega, Nat.zero_add] at h'
  exact ⟨_, h'⟩

/-- An odd block that ends the tape, against a longer block: the machine halts. -/
theorem odd_halts (n y : Nat) (ho : n % 2 = 1) (h : n < 4 * y) (L : List Nat) : Stops (.C, 2 :: ones y L, ones n []) := by
  obtain ⟨t, g⟩ := eat_all (n / 4) y (by omega) L (ones (n % 4) [])
  rw [ones_add, show 4 * (n / 4) + n % 4 = n by omega] at g
  refine Stops.pre g ?_
  obtain h1 | h3 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  · rw [h1]
    exact Stops.pre (turn2 _ _ _ _) (back_halt _ _)
  · rw [h3]
    exact Stops.pre (eat2 _ _ _ _) (Stops.pre (turn3 _ _ _ _) (back_halt _ _))

/-- The same with `3 1` behind the odd block. -/
theorem odd_halts' (n y : Nat) (ho : n % 2 = 1) (h : n < 4 * y) (L : List Nat) :
    Stops (.C, 2 :: ones y L, ones n [2, 0]) := by
  obtain ⟨t, g⟩ := eat_all (n / 4) y (by omega) L (ones (n % 4) [2, 0])
  rw [ones_add, show 4 * (n / 4) + n % 4 = n by omega] at g
  refine Stops.pre g ?_
  obtain h1 | h3 : n % 4 = 1 ∨ n % 4 = 3 := by omega
  · rw [h1]
    exact Stops.pre (turn2 _ _ _ _) (back_halt' _ _)
  · rw [h3]
    exact Stops.pre (eat2 _ _ _ _) (Stops.pre (turn3 _ _ _ _) (back_halt' _ _))

/-- The signal 1 behind a block of `q` digits, then a gap of `x` digits, a digit `m + 1`, and a block of `y` digits. -/
def Signal (q x m y : Nat) (L : List Nat) : S := (.C, ones q (0 :: ones x (m :: ones y L)), [])

theorem to_mark (p x m y : Nat) (L : List Nat) :
    ∃ t, Go t (Signal (4 * x + p + 3) x m y L) (.C, ones (5 * x + 2) ((m + 4) :: ones y L), ones p [0]) := by
  have h₁ : Go (4 * x + p + 2 + 3) (Signal (4 * x + p + 3) x m y L)
      (.C, 2 :: ones x (m :: ones y L), ones (4 * x) (ones (p + 2) [0])) := by
    rw [ones_add]
    cases x with
    | zero => exact reflect _ m _ []
    | succ x => exact reflect _ 1 _ []
  have h₂ := eat x 0 (m :: ones y L) (ones (p + 2) [0])
  rw [Nat.zero_add] at h₂
  exact ⟨_, (h₁.trans h₂).trans (eat2 _ _ _ _)⟩

/-- **An excursion that halts, for every size**: the gap is even, and the block is `4x + 8` digits long. -/
theorem mark3_even (x y : Nat) (L : List Nat) (hx : x % 2 = 0) (h : 5 * x + 7 < 4 * y) :
    Stops (Signal (4 * x + 8) x 2 y L) := by
  obtain ⟨t, g⟩ := to_mark 5 x 2 y L
  refine Stops.pre g (Stops.pre (eat3 _ 3 _ _) (Stops.pre (eat3 _ 0 _ _) ?_))
  cases y with
  | zero => omega
  | succ y => exact Stops.pre (reflect _ 1 _ _) (odd_halts' (5 * x + 7) (y + 1) (by omega) h L)

theorem mark3_odd (x y : Nat) (L : List Nat) (hx : x % 2 = 1) (h : 5 * x + 8 < 4 * y) :
    Stops (Signal (4 * x + 7) x 2 y L) := by
  obtain ⟨t, g⟩ := to_mark 4 x 2 y L
  refine Stops.pre g (Stops.pre (eat3 _ 3 _ _) (Stops.pre (eat3 _ 0 _ _) ?_))
  cases y with
  | zero => omega
  | succ y =>
    refine Stops.pre (reflect _ 1 _ _) ?_
    have := odd_halts (5 * x + 8) (y + 1) (by omega) h L
    rw [← ones_far (5 * x + 7) []] at this
    exact this

theorem mark6_even (x y : Nat) (L : List Nat) (hx : x % 2 = 0) (h : 5 * x + 11 < 4 * y) :
    Stops (Signal (4 * x + 9) x 5 y L) := by
  obtain ⟨t, g⟩ := to_mark 6 x 5 y L
  refine Stops.pre g (Stops.pre (eat3 _ 6 _ _) (Stops.pre (eat3 _ 3 _ _) (Stops.pre (eat3 _ 0 _ _) ?_)))
  cases y with
  | zero => omega
  | succ y =>
    refine Stops.pre (reflect _ 1 _ _) ?_
    have := odd_halts (5 * x + 11) (y + 1) (by omega) h L
    rw [← ones_far (5 * x + 10) []] at this
    exact this

theorem mark6_odd (x y : Nat) (L : List Nat) (hx : x % 2 = 1) (h : 5 * x + 10 < 4 * y) :
    Stops (Signal (4 * x + 10) x 5 y L) := by
  obtain ⟨t, g⟩ := to_mark 7 x 5 y L
  refine Stops.pre g (Stops.pre (eat3 _ 6 _ _) (Stops.pre (eat3 _ 3 _ _) (Stops.pre (eat3 _ 0 _ _) ?_)))
  cases y with
  | zero => omega
  | succ y => exact Stops.pre (reflect _ 1 _ _) (odd_halts' (5 * x + 10) (y + 1) (by omega) h L)

/-- **The full reset, for every size**: `2^(4b+3) 1 2^b 1` becomes one block. -/
theorem carry_reset (b : Nat) :
    ∃ t, Go t (.C, ones (4 * b + 3) (0 :: ones b [0]), []) (.C, ones (5 * b + 5) [], []) := by
  have h₁ : ∃ t, Go t (.C, ones (4 * b + 3) (0 :: ones b [0]), []) (.C, ones (5 * b + 2) [4], [0]) := by
    have := to_mark 0 b 0 0 []
    exact this
  obtain ⟨t, h₁⟩ := h₁
  have h₂ := turn3 (5 * b + 2) 1 [] [0]
  rw [show ones (5 * b + 2) (bump [0]) = ones (5 * b + 3) [] from ones_far _ _] at h₂
  have h₃ := back_nil (5 * b + 3) [0, 1]
  rw [show ones (5 * b + 3) (bump [0, 1]) = ones (5 * b + 5) [] from ones_add _ 2 []] at h₃
  exact ⟨_, h₁.trans (h₂.trans h₃)⟩

end H25899

#print axioms H25899.mark3_even
#print axioms H25899.carry_reset

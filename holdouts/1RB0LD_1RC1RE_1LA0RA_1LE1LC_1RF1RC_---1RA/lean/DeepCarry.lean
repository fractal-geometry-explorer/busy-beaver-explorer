import SizeMap

/-!
# Every tail that halts, for a mark `3j + 2`

A carry brings a tail of `q` groups to a gap of `x` groups 110, a marked group with number `m = 3j + 2` and a long gap of `y` groups.
After the first reflection there are `b = q - 1` groups on the side of the head (`Wall`).

* If `b` is one of the numbers `tail 0`, `tail 1`, `tail 2`, ..., the machine halts (`halts_at`).
* If it is not, the head comes back to the end of the tape without a halt (`comes_back`).

`tail 0` is the tail that runs out just behind the mark.  A longer tail passes the mark, and its first piece leaves a new gap `gap x j`
and a new mark (6 or 3) in the long gap, so the rest of the tail is in the same situation again: `tail (n + 1)`.
The new gap is more than six times the old one, so the numbers `tail n` grow at least like `6^n` (`far_apart`).
-/

set_option autoImplicit false

namespace H41716

open TM

/-- The head at the marked group `1110`, a gap of `x`, the mark `3j + 2` and a gap of `y`; `b` groups on the other side. -/
def Wall (x j y b : Nat) (L : List Nat) : S := (.C, 2 :: ones x ((3 * j + 2) :: ones y L), ones b [0])

theorem carry_wall (x j y b : Nat) (L : List Nat) : ∃ t, Go t (Carry (b + 1) x (3 * j + 2) y L) (Wall x j y b L) := by
  cases x with
  | zero => exact ⟨_, reflect b _ _ []⟩
  | succ x => exact ⟨_, reflect b 1 _ []⟩

/-- The groups that a gap and its mark leave on the other side. -/
def rest (x j : Nat) : Nat := 5 * x + 3 * j + 7

/-- The gap and the mark that the block `rest x j` makes. -/
def gap (x j : Nat) : Nat := 5 * (rest x j / 4) + (rest x j % 4 + (rest x j % 4 + 1) / 2)
def mark (x j : Nat) : Nat := if rest x j % 4 < 2 then 1 else 0

/-- The tails that halt. -/
def tail : Nat → Nat → Nat → Nat
  | 0, x, j => 4 * x + 2 * j + 6 + rest x j % 2
  | n + 1, x, j => 4 * x + 2 * j + 7 + rest x j % 2 + tail n (gap x j) (mark x j)

/-- The head comes back to the end of the tape. -/
def Back (s : S) : Prop := ∃ L, Go 0 s (.C, L, [])

theorem Back.pre {t : Nat} {a b : S} (h : Go t a b) (hb : Back b) : Back a := by
  obtain ⟨L, g⟩ := hb
  exact ⟨L, (h.trans g).weaken (Nat.zero_le _)⟩

/-- The tail runs out at a marked group. -/
theorem back_of_turn (a n : Nat) (hn : n < 2) (Y : List Nat) : Back (.B, Y, ones a (bump (ones n [0]))) := by
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact ⟨_, (show Go _ (.B, Y, ones a [1]) _ from by rw [ones_far a []]; exact back_nil _ _).weaken (Nat.zero_le _)⟩
  · exact Back.pre (b_run a Y _) ⟨_, (Go.run (n := 5) rfl).weaken (Nat.zero_le _)⟩

theorem back_worn (i a n : Nat) (W : List Nat) (h : n < 2 * i) : Back (.C, ones a ((3 * i) :: W), ones n [0]) := by
  induction i generalizing a n with
  | zero => omega
  | succ i ih =>
    by_cases hn : n < 2
    · exact Back.pre (turn3 a (3 * i) W _) (back_of_turn a n hn _)
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact Back.pre (eat3 a (3 * i) W _) (ih _ n (by omega))

/-- A block that ends in a group `1 0`, against a longer block. -/
theorem back_eat (a y n : Nat) (L : List Nat) (h : n < 4 * y) : Back (.C, ones a (2 :: ones y L), ones n [0]) := by
  have g := eat (n / 4) a (1 :: ones (y - n / 4 - 1) L) (ones (n % 4) [0])
  rw [ones_add, show 4 * (n / 4) + n % 4 = n by omega, ones_far, ones_add, show n / 4 + 1 + (y - n / 4 - 1) = y by omega] at g
  refine Back.pre g ?_
  by_cases hr : n % 4 < 2
  · exact Back.pre (turn2 _ _ _ _) (back_of_turn _ _ hr _)
  · obtain ⟨k, hk⟩ : ∃ k, n % 4 = k + 2 := ⟨n % 4 - 2, by omega⟩
    rw [hk]
    exact Back.pre (eat2 _ _ _ _) (Back.pre (turn3 _ _ _ _) (back_of_turn _ k (by omega) _))

/-- A tail that does not get past the mark. -/
theorem back_short (x j y b : Nat) (L : List Nat) (h : b < 4 * x + 2 * j + 6) : Back (Wall x j y b L) := by
  unfold Wall
  by_cases hx : b < 4 * x
  · exact back_eat 0 x b _ hx
  · have g := eat x 0 ((3 * j + 2) :: ones y L) (ones (b - 4 * x) [0])
    rw [ones_add, show 4 * x + (b - 4 * x) = b by omega, Nat.zero_add] at g
    refine Back.pre g ?_
    by_cases hr : b - 4 * x < 2
    · exact Back.pre (turn2 _ _ _ _) (back_of_turn _ _ hr _)
    · obtain ⟨n, hn⟩ : ∃ n, b - 4 * x = n + 2 := ⟨b - 4 * x - 2, by omega⟩
      rw [hn]
      exact Back.pre (eat2 _ _ _ _) (back_worn (j + 2) _ n _ (by omega))

/-- An even block that ends the tape, against a longer block. -/
theorem even_back (n y : Nat) (he : n % 2 = 0) (h : n < 4 * y) (L : List Nat) : Back (.C, 2 :: ones y L, ones n []) := by
  obtain ⟨t, g⟩ := eat_all (n / 4) y (by omega) L (ones (n % 4) [])
  rw [ones_add, show 4 * (n / 4) + n % 4 = n by omega] at g
  refine Back.pre g ?_
  obtain h0 | h2 : n % 4 = 0 ∨ n % 4 = 2 := by omega
  · rw [h0]
    exact Back.pre (turn2 _ _ _ _) ⟨_, (back_end _ _).weaken (Nat.zero_le _)⟩
  · rw [h2]
    exact Back.pre (eat2 _ _ _ _) (Back.pre (turn3 _ _ _ _) ⟨_, (back_end _ _).weaken (Nat.zero_le _)⟩)

/-- A longer tail passes the mark. -/
theorem wall_pass (x j y c : Nat) (L : List Nat) (hy : 0 < y) :
    ∃ t, Go t (Wall x j y (4 * x + 2 * j + 6 + c) L) (.C, 2 :: ones y L, ones (rest x j) (bump (ones c [0]))) := by
  obtain ⟨y, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
  have g := eat x 0 ((3 * j + 2) :: ones (y + 1) L) (ones (2 * j + 6) (ones c [0]))
  rw [ones_add, ones_add, show 4 * x + (2 * j + 6) + c = 4 * x + 2 * j + 6 + c by omega, Nat.zero_add] at g
  exact ⟨_, g.trans (pass j (5 * x) 1 (ones y L) (ones c [0]))⟩

/-- The first piece of the tail makes a new gap and a new mark, and the rest of the tail stands before them. -/
theorem wall_next (x j y c : Nat) (L : List Nat) (hy : rest x j / 4 < y) :
    ∃ t, Go t (Wall x j y (4 * x + 2 * j + 7 + rest x j % 2 + c) L)
      (Wall (gap x j) (mark x j) (y - rest x j / 4 - 1) c L) := by
  obtain ⟨t, g⟩ := wall_pass x j y (1 + rest x j % 2 + c) L (by omega)
  rw [show 4 * x + 2 * j + 6 + (1 + rest x j % 2 + c) = 4 * x + 2 * j + 7 + rest x j % 2 + c by omega] at g
  have hb : bump (ones (1 + rest x j % 2 + c) [0]) = 2 :: ones (rest x j % 2 + c) [0] := by
    rw [show 1 + rest x j % 2 + c = rest x j % 2 + c + 1 by omega]; rfl
  rw [hb] at g
  obtain ⟨u, e⟩ := eat_all (rest x j / 4) y hy L (ones (rest x j % 4) (2 :: ones (rest x j % 2 + c) [0]))
  rw [ones_add, show 4 * (rest x j / 4) + rest x j % 4 = rest x j by omega] at e
  refine ⟨_, (g.trans e).trans (u := 0) ?_⟩
  unfold Wall gap mark
  generalize rest x j / 4 = k
  obtain h | h | h | h : rest x j % 4 = 0 ∨ rest x j % 4 = 1 ∨ rest x j % 4 = 2 ∨ rest x j % 4 = 3 := by omega
  · rw [h, show rest x j % 2 = 0 by omega, Nat.zero_add]; exact stop0 _ _ _
  · rw [h, show rest x j % 2 = 1 by omega, Nat.add_comm 1 c]; exact stop1 _ _ _
  · rw [h, show rest x j % 2 = 0 by omega, Nat.zero_add]; exact stop2 _ _ _
  · rw [h, show rest x j % 2 = 1 by omega, Nat.add_comm 1 c]; exact stop3 _ _ _

theorem room (x j y b : Nat) (h : 4 * x + 2 * j + 6 ≤ b) (hy : 2 * b + 2 ≤ 5 * y) : 5 * (rest x j / 4 + 1) ≤ 2 * (4 * x + 2 * j + 7) ∧
    rest x j / 4 < y := by
  unfold rest; omega

/-- **The tails `tail n` halt.** -/
theorem halts_at (n x j y : Nat) (L : List Nat) (hy : 2 * tail n x j + 2 ≤ 5 * y) : Stops (Wall x j y (tail n x j) L) := by
  induction n generalizing x j y with
  | zero =>
    have hr := room x j y (tail 0 x j) (by unfold tail; omega) hy
    obtain ⟨t, g⟩ := wall_pass x j y (rest x j % 2) L (by omega)
    refine Stops.pre g ?_
    obtain h | h : rest x j % 2 = 0 ∨ rest x j % 2 = 1 := by omega
    · rw [h]
      have := odd_halts (rest x j + 1) y (by omega) (by omega) L
      rw [← ones_far] at this
      exact this
    · rw [h]
      exact odd_halts' (rest x j) y h (by omega) L
  | succ n ih =>
    have hr := room x j y (tail (n + 1) x j) (by simp only [tail]; omega) hy
    obtain ⟨t, g⟩ := wall_next x j y (tail n (gap x j) (mark x j)) L hr.2
    refine Stops.pre g (ih _ _ _ ?_)
    simp only [tail] at hy
    omega

/-- **All other tails come back**: the head reaches the end of the tape again. -/
theorem comes_back (b : Nat) : ∀ (x j y : Nat) (L : List Nat), 2 * b + 2 ≤ 5 * y → (∀ n, b ≠ tail n x j) → Back (Wall x j y b L) := by
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro x j y L hy hb
    by_cases h : b < 4 * x + 2 * j + 6
    · exact back_short x j y b L h
    · have hr := room x j y b (by omega) hy
      have h0 := hb 0
      simp only [tail] at h0
      by_cases hc : 4 * x + 2 * j + 7 + rest x j % 2 ≤ b
      · obtain ⟨c, rfl⟩ : ∃ c, b = 4 * x + 2 * j + 7 + rest x j % 2 + c := ⟨b - (4 * x + 2 * j + 7 + rest x j % 2), by omega⟩
        obtain ⟨t, g⟩ := wall_next x j y c L hr.2
        refine Back.pre g (ih c (by omega) _ _ _ _ (by omega) ?_)
        intro n e
        exact hb (n + 1) (by simp only [tail]; omega)
      · -- the tail runs out on the mark, and the block left behind is odd with nothing after it
        have ho : rest x j % 2 = 1 := by omega
        obtain rfl : b = 4 * x + 2 * j + 6 + 0 := by omega
        obtain ⟨t, g⟩ := wall_pass x j y 0 L (by omega)
        refine Back.pre g ?_
        have := even_back (rest x j + 1) y (by omega) (by unfold rest; omega) L
        rw [← ones_far] at this
        exact this

/-! ## Marks that never halt -/

theorem back_two_more (i a y n : Nat) (L : List Nat) (h : n < 4 * y) :
    Back (.C, ones a ((3 * i + 2) :: ones y L), ones n [0]) := by
  induction i generalizing a n with
  | zero => exact back_eat a y n L h
  | succ i ih =>
    by_cases hn : n < 2
    · exact Back.pre (turn3 a (3 * i + 2) _ _) (back_of_turn a n hn _)
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact Back.pre (eat3 a (3 * i + 2) _ _) (ih _ n (by omega))

/-- **A mark `3j + 1` never halts**, if the gap behind it is long enough: it becomes a mark 2 again, which eats the gap behind. -/
theorem carry_never (x j y b : Nat) (L : List Nat) (hy : b < 4 * y) : Back (Carry (b + 1) x (3 * j + 1) y L) := by
  have g : ∃ t, Go t (Carry (b + 1) x (3 * j + 1) y L) (.C, 2 :: ones x ((3 * j + 1) :: ones y L), ones b [0]) := by
    cases x with
    | zero => exact ⟨_, reflect b _ _ []⟩
    | succ x => exact ⟨_, reflect b 1 _ []⟩
  obtain ⟨t, g⟩ := g
  refine Back.pre g ?_
  by_cases hx : b < 4 * x
  · exact back_eat 0 x b _ hx
  · have g := eat x 0 ((3 * j + 1) :: ones y L) (ones (b - 4 * x) [0])
    rw [ones_add, show 4 * x + (b - 4 * x) = b by omega] at g
    refine Back.pre g ?_
    by_cases hr : b - 4 * x < 2
    · exact Back.pre (turn2 _ _ _ _) (back_of_turn _ _ hr _)
    · obtain ⟨n, hn⟩ : ∃ n, b - 4 * x = n + 2 := ⟨b - 4 * x - 2, by omega⟩
      rw [hn]
      exact Back.pre (eat2 _ _ _ _) (back_two_more (j + 1) _ y n L (by omega))

/-! ## The numbers `tail n` -/

theorem gap_grows (x j : Nat) : 6 * x + 1 ≤ gap x j := by
  unfold gap rest; omega

/-- Few tails halt: `tail n` is at least `4 * 6^n * x`. -/
theorem far_apart (n x j : Nat) : 4 * 6 ^ n * x < tail n x j := by
  induction n generalizing x j with
  | zero => simp only [tail]; omega
  | succ n ih =>
    have h := ih (gap x j) (mark x j)
    have g := Nat.mul_le_mul_left (4 * 6 ^ n) (Nat.le_of_succ_le (gap_grows x j))
    have e : 4 * 6 ^ (n + 1) * x = 4 * 6 ^ n * (6 * x) := by
      rw [Nat.pow_succ, ← Nat.mul_assoc 4, Nat.mul_assoc (4 * 6 ^ n)]
    simp only [tail]
    omega

/-- **Which carries halt**, in one statement: with a tail of `b + 1` groups, a gap `x`, a mark `3j + 2` and enough groups behind the mark,
the machine halts if `b` is one of the numbers `tail n x j`, and otherwise the head comes back to the end of the tape. -/
theorem carry_law (x j y b : Nat) (L : List Nat) (hy : 2 * b + 2 ≤ 5 * y) :
    ((∃ n, b = tail n x j) ∧ Stops (Carry (b + 1) x (3 * j + 2) y L)) ∨
      ((∀ n, b ≠ tail n x j) ∧ Back (Carry (b + 1) x (3 * j + 2) y L)) := by
  obtain ⟨t, g⟩ := carry_wall x j y b L
  by_cases h : ∃ n, b = tail n x j
  · obtain ⟨n, rfl⟩ := h
    exact .inl ⟨⟨n, rfl⟩, Stops.pre g (halts_at n x j y L hy)⟩
  · have h' : ∀ n, b ≠ tail n x j := fun n e => h ⟨n, e⟩
    exact .inr ⟨h', Back.pre g (comes_back b x j y L hy h')⟩

end H41716

#print axioms H41716.carry_law
#print axioms H41716.carry_never
#print axioms H41716.far_apart

import DeepCarry

/-!
# Marks that melt into the gap behind them

A mark with number `3j` in front of a tail is worn down to a plain group 110, so the gaps before and behind it become one block, and the head
goes on to the next mark.  An old mark `3i + 1` behind it does the same.  So the head meets a row of melting marks (`row`), and then a mark
that does not melt:

* `3i + 2`: it becomes a mark 2 and eats the long gap behind it, and the head comes back (`melt_never`);
* `3i`: it turns the block round, and the halting tails are given by the numbers `tail n` of `DeepCarry.lean` again (`melt_law`).
-/

set_option autoImplicit false

namespace H41716

open TM

/-- Melting marks `3i + 1`, each with a gap of `y` groups behind it, in front of `W`. -/
def row : List (Nat × Nat) → List Nat → List Nat
  | [], W => W
  | (i, y) :: ms, W => (3 * i + 1) :: ones y (row ms W)

/-- What a row costs on the side of the tail, and the groups it leaves in front. -/
def cost : List (Nat × Nat) → Nat
  | [] => 0
  | (i, _) :: ms => 2 * i + cost ms
def yield : List (Nat × Nat) → Nat
  | [] => 0
  | (i, y) :: ms => 3 * i + 1 + y + yield ms

theorem wear_to (i r a : Nat) (W R : List Nat) :
    Go 0 (.C, ones a ((3 * i + r) :: W), ones (2 * i) R) (.C, ones (a + 3 * i) (r :: W), R) := by
  induction i generalizing a with
  | zero => rw [Nat.mul_zero, Nat.zero_add]; exact Go.refl _
  | succ i ih =>
    have h := (eat3 a (3 * i + r) W (ones (2 * i) R)).trans (ih (a + 3))
    rw [show a + 3 + 3 * i = a + 3 * (i + 1) by omega, show 3 * i + r + 3 = 3 * (i + 1) + r by omega] at h
    exact h.weaken (Nat.zero_le _)

theorem back_in (i r a n : Nat) (W : List Nat) (h : n < 2 * i) : Back (.C, ones a ((3 * i + r) :: W), ones n [0]) := by
  induction i generalizing a n with
  | zero => omega
  | succ i ih =>
    rw [show 3 * (i + 1) + r = 3 * i + r + 3 by omega]
    by_cases hn : n < 2
    · exact Back.pre (turn3 a _ W _) (back_of_turn a n hn _)
    · obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact Back.pre (eat3 a _ W _) (ih _ n (by omega))

theorem row_short (ms : List (Nat × Nat)) (a n : Nat) (W : List Nat) (h : n < cost ms) : Back (.C, ones a (row ms W), ones n [0]) := by
  induction ms generalizing a n with
  | nil => exact absurd h (Nat.not_lt_zero _)
  | cons p ms ih =>
    obtain ⟨i, y⟩ := p
    simp only [cost] at h
    by_cases hi : n < 2 * i
    · exact back_in i 1 a n _ hi
    · have g := wear_to i 1 a (ones y (row ms W)) (ones (n - 2 * i) [0])
      rw [ones_add, show 2 * i + (n - 2 * i) = n by omega, ones_far, ones_add] at g
      exact Back.pre g (ih _ _ (by omega))

theorem row_pass (ms : List (Nat × Nat)) (a n : Nat) (W : List Nat) :
    Go 0 (.C, ones a (row ms W), ones (cost ms + n) [0]) (.C, ones (a + yield ms) W, ones n [0]) := by
  induction ms generalizing a with
  | nil => simp only [cost, Nat.zero_add]; exact Go.refl _
  | cons p ms ih =>
    obtain ⟨i, y⟩ := p
    have g := wear_to i 1 a (ones y (row ms W)) (ones (cost ms + n) [0])
    rw [ones_add, ones_far, ones_add] at g
    have h := g.trans (ih (a + 3 * i + 1 + y))
    simp only [cost, yield]
    rw [show 2 * i + cost ms + n = 2 * i + (cost ms + n) by omega,
      show a + (3 * i + 1 + y + yield ms) = a + 3 * i + 1 + y + yield ms by omega]
    exact h

/-- Such a carry: a tail of `b + 1` groups, a gap `x`, the mark `3j`, a gap `y`, melting marks `ms`, and then `W`. -/
def Melt (b x j y : Nat) (ms : List (Nat × Nat)) (W : List Nat) : S := Carry (b + 1) x (3 * j) y (row ms W)

/-- What the tail must pay before the head is at `W`, and the block in front of `W` then. -/
def price (x j : Nat) (ms : List (Nat × Nat)) : Nat := 4 * x + 2 * j + 4 + cost ms
def front (x j y : Nat) (ms : List (Nat × Nat)) : Nat := 5 * x + 3 * j + 6 + y + yield ms

theorem melt_wall (b x j y : Nat) (W : List Nat) :
    ∃ t, Go t (Carry (b + 1) x (3 * j) y W) (.C, 2 :: ones x ((3 * j) :: ones y W), ones b [0]) := by
  cases x with
  | zero => exact ⟨_, reflect b _ _ []⟩
  | succ x => exact ⟨_, reflect b 1 _ []⟩

theorem melt_short (b x j y : Nat) (ms : List (Nat × Nat)) (W : List Nat) (h : b < price x j ms) : Back (Melt b x j y ms W) := by
  unfold price at h
  obtain ⟨t, g⟩ := melt_wall b x j y (row ms W)
  refine Back.pre g ?_
  by_cases hx : b < 4 * x
  · exact back_eat 0 x b _ hx
  · have g := eat x 0 ((3 * j) :: ones y (row ms W)) (ones (b - 4 * x) [0])
    rw [ones_add, show 4 * x + (b - 4 * x) = b by omega] at g
    refine Back.pre g ?_
    by_cases hr : b - 4 * x < 2
    · exact Back.pre (turn2 _ _ _ _) (back_of_turn _ _ hr _)
    · obtain ⟨n, hn⟩ : ∃ n, b - 4 * x = n + 2 := ⟨b - 4 * x - 2, by omega⟩
      rw [hn]
      exact Back.pre (eat2 _ _ _ _) (row_short ((j + 1, y) :: ms) _ n W (by simp only [cost]; omega))

theorem melt_pass (n x j y : Nat) (ms : List (Nat × Nat)) (W : List Nat) :
    ∃ t, Go t (Melt (price x j ms + n) x j y ms W) (.C, ones (front x j y ms) W, ones n [0]) := by
  obtain ⟨t, g⟩ := melt_wall (price x j ms + n) x j y (row ms W)
  have e := eat x 0 ((3 * j) :: ones y (row ms W)) (ones (2 + (cost ((j + 1, y) :: ms) + n)) [0])
  rw [ones_add, show 4 * x + (2 + (cost ((j + 1, y) :: ms) + n)) = price x j ms + n by simp only [cost, price]; omega] at e
  rw [← ones_add 2] at e
  have h := ((g.trans e).trans (eat2 _ _ _ _)).trans (row_pass ((j + 1, y) :: ms) (0 + 5 * x + 2) n W)
  rw [show 0 + 5 * x + 2 + yield ((j + 1, y) :: ms) = front x j y ms by simp only [yield, front]; omega] at h
  exact ⟨_, h⟩

/-- **After the melting marks a mark `3i + 2`**: no tail halts. -/
theorem melt_never (b x j y i z : Nat) (ms : List (Nat × Nat)) (L : List Nat) (hz : b < price x j ms + 4 * z) :
    Back (Melt b x j y ms ((3 * i + 2) :: ones z L)) := by
  by_cases h : b < price x j ms
  · exact melt_short b x j y ms _ h
  · obtain ⟨n, rfl⟩ : ∃ n, b = price x j ms + n := ⟨b - price x j ms, by omega⟩
    obtain ⟨t, g⟩ := melt_pass n x j y ms ((3 * i + 2) :: ones z L)
    exact Back.pre g (back_two_more i _ z n L (by omega))

/-! ## A block that has been turned round -/

def gapOf (B : Nat) : Nat := 5 * (B / 4) + (B % 4 + (B % 4 + 1) / 2)
def markOf (B : Nat) : Nat := if B % 4 < 2 then 1 else 0

/-- The rests of a tail that halt behind a block of `B` groups. -/
def bad (B : Nat) : Nat → Nat
  | 0 => B % 2
  | n + 1 => 1 + B % 2 + tail n (gapOf B) (markOf B)

theorem turned_law (B c z : Nat) (L : List Nat) (hz : 5 * (B / 4 + 1) + 2 * c < 5 * z) :
    ((∃ n, c = bad B n) ∧ Stops (.C, 2 :: ones z L, ones B (bump (ones c [0])))) ∨
      ((∀ n, c ≠ bad B n) ∧ Back (.C, 2 :: ones z L, ones B (bump (ones c [0])))) := by
  by_cases h0 : c = B % 2
  · refine .inl ⟨⟨0, h0⟩, ?_⟩
    obtain h | h : B % 2 = 0 ∨ B % 2 = 1 := by omega
    · rw [h0, h]
      have := odd_halts (B + 1) z (by omega) (by omega) L
      rw [← ones_far] at this
      exact this
    · rw [h0, h]
      exact odd_halts' B z h (by omega) L
  · by_cases hc : 1 + B % 2 ≤ c
    · obtain ⟨d, rfl⟩ : ∃ d, c = 1 + B % 2 + d := ⟨c - (1 + B % 2), by omega⟩
      have g : ∃ t, Go t (.C, 2 :: ones z L, ones B (bump (ones (1 + B % 2 + d) [0])))
          (Wall (gapOf B) (markOf B) (z - B / 4 - 1) d L) := by
        have hb : bump (ones (1 + B % 2 + d) [0]) = 2 :: ones (B % 2 + d) [0] := by
          rw [show 1 + B % 2 + d = B % 2 + d + 1 by omega]; rfl
        rw [hb]
        obtain ⟨u, e⟩ := eat_all (B / 4) z (by omega) L (ones (B % 4) (2 :: ones (B % 2 + d) [0]))
        rw [ones_add, show 4 * (B / 4) + B % 4 = B by omega] at e
        refine ⟨_, e.trans (u := 0) ?_⟩
        unfold Wall gapOf markOf
        generalize B / 4 = k
        obtain h | h | h | h : B % 4 = 0 ∨ B % 4 = 1 ∨ B % 4 = 2 ∨ B % 4 = 3 := by omega
        · rw [h, show B % 2 = 0 by omega, Nat.zero_add]; exact stop0 _ _ _
        · rw [h, show B % 2 = 1 by omega, Nat.add_comm 1 d]; exact stop1 _ _ _
        · rw [h, show B % 2 = 0 by omega, Nat.zero_add]; exact stop2 _ _ _
        · rw [h, show B % 2 = 1 by omega, Nat.add_comm 1 d]; exact stop3 _ _ _
      obtain ⟨t, g⟩ := g
      by_cases hd : ∃ n, d = tail n (gapOf B) (markOf B)
      · obtain ⟨n, rfl⟩ := hd
        exact .inl ⟨⟨n + 1, rfl⟩, Stops.pre g (halts_at n _ _ _ L (by omega))⟩
      · refine .inr ⟨?_, Back.pre g (comes_back d _ _ _ L (by omega) fun n e => hd ⟨n, e⟩)⟩
        intro n e
        cases n with
        | zero => exact h0 e
        | succ n => exact hd ⟨n, by simp only [bad] at e; omega⟩
    · have ho : B % 2 = 1 := by omega
      obtain rfl : c = 0 := by omega
      refine .inr ⟨?_, ?_⟩
      · intro n e
        cases n with
        | zero => exact h0 e
        | succ n => simp only [bad] at e; omega
      · have := even_back (B + 1) z (by omega) (by omega) L
        rw [← ones_far] at this
        exact this

/-- **After the melting marks a mark `3i`**: the machine halts exactly if the tail is one of a list of numbers.  `B` is the block that is turned
round, and `P` is what the tail pays until then. -/
theorem melt_law (b x j y i z : Nat) (ms : List (Nat × Nat)) (L : List Nat) (B P : Nat)
    (hB : B + 1 = front x j y ms + 3 * i) (hP : P = price x j ms + 2 * i) (hz : 5 * (B / 4 + 1) + 2 * (b - P) < 5 * z) :
    ((∃ n, b = P + bad B n) ∧ Stops (Melt b x j y ms ((3 * i) :: ones z L))) ∨
      ((∀ n, b ≠ P + bad B n) ∧ Back (Melt b x j y ms ((3 * i) :: ones z L))) := by
  by_cases h : b < P
  · refine .inr ⟨fun n e => by omega, ?_⟩
    by_cases h' : b < price x j ms
    · exact melt_short b x j y ms _ h'
    · obtain ⟨n, rfl⟩ : ∃ n, b = price x j ms + n := ⟨b - price x j ms, by omega⟩
      obtain ⟨t, g⟩ := melt_pass n x j y ms ((3 * i) :: ones z L)
      exact Back.pre g (back_worn i _ n _ (by omega))
  · obtain ⟨c, rfl⟩ : ∃ c, b = P + c := ⟨b - P, by omega⟩
    obtain ⟨z, rfl⟩ : ∃ k, z = k + 1 := ⟨z - 1, by omega⟩
    obtain ⟨t, g⟩ := melt_pass (2 * i + c) x j y ms ((3 * i) :: ones (z + 1) L)
    rw [show price x j ms + (2 * i + c) = P + c by omega, ← ones_add (2 * i) c] at g
    have g := g.trans (wear i (front x j y ms) (ones (z + 1) L) (ones c [0]))
    rw [← hB] at g
    have g := g.trans (reflect B 1 (ones z L) (ones c [0]))
    obtain ⟨⟨n, e⟩, h⟩ | ⟨e, h⟩ := turned_law B c (z + 1) L (by omega)
    · exact .inl ⟨⟨n, by omega⟩, Stops.pre g h⟩
    · exact .inr ⟨fun n e' => e n (by omega), Back.pre g h⟩

end H41716

#print axioms H41716.melt_never
#print axioms H41716.melt_law

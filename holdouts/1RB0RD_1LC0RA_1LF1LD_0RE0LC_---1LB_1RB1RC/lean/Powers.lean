import Ends
import Std.Data.HashMap

/-!
# 2^j sweeps on a row of ones

After a converting end event the counter begins with a long row of ones.  The first sweep runs through all of them; the
question is when the carry gets through them again.  `row_sweeps` answers for a power of two at a time: if `a^(2^j)`,
applied to m ones, leaves a single section g, then one of the 2^j sweeps gets through these m ones and all others stop
inside; so if a carry in state g stops on the rest of the digits, all 2^j sweeps stop inside the digits.

`a^(2^j)` on the row is followed by a table (`Tab`): nodes of a straight-line program and entries (node, digit), as in
`Orbit.lean`.  `build` makes the table by hash-consing.  Nothing is proved about `build`: `good` checks the finished table entry by
entry with `okAll`, and `good_sound` uses only that check.  About 50 million entries are enough for j = 96.

`sweeps_long` counts steps: a sweep over a wall of n + 1 pairs takes at least 6n steps, so k sweeps take at least 3k(k - 1).
-/

namespace H74982

open TM

/-! ## Digit strings in two parts -/

theorem trW_digits (w : List Q) (xs ys : List Bool) :
    trW w (xs ++ ys) = ((trW w xs).1 ++ (trW (trW w xs).2 ys).1, (trW (trW w xs).2 ys).2) := by
  induction xs generalizing w with
  | nil => simp [trW]
  | cons x xs ih => simp [trW, ih]

/-- Three ones bring a carry back to its state. -/
theorem trW_three (g : Q) (r : List Bool) : (trW [g] (true :: true :: true :: r)).2 = (trW [g] r).2 := by
  cases g <;> rfl

theorem trW_threes (g : Q) (k : Nat) (r : List Bool) :
    (trW [g] (List.replicate (3 * k) true ++ r)).2 = (trW [g] r).2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by omega]
    simp only [List.replicate_succ, List.cons_append]
    rw [trW_three, ih]

/-! ## Tables -/

/-- Nodes, and for digits 0 and 1 the entries: 0 for none, else 2 * (node of the sections) + (new digit) + 1. -/
structure Tab where
  nodes : Array Node
  e0 : Array Nat
  e1 : Array Nat

def Tab.T (t : Tab) (i : Nat) : Node := t.nodes.getD i .eps

def Tab.E (t : Tab) (i : Nat) (x : Bool) : Option (Nat × Bool) :=
  match (if x then t.e1 else t.e0).getD i 0 with
  | 0 => none
  | c + 1 => some (c / 2, c % 2 == 1)

theorem Tab.E_lt (t : Tab) (i : Nat) (x : Bool) (e : Nat × Bool) (h : t.E i x = some e) :
    i < max t.e0.size t.e1.size := by
  unfold Tab.E at h
  cases x
  · by_cases hi : i < t.e0.size
    · omega
    · simp [Array.getD, hi] at h
  · by_cases hi : i < t.e1.size
    · omega
    · simp [Array.getD, hi] at h

/-- Node i is `a^(2^j)`, by repeated squaring. -/
def isPow (T : Nat → Node) : Nat → Nat → Bool
  | 0, i => decide (T i = .gen .a)
  | j + 1, i =>
    match T i with
    | .cat p q => decide (p = q) && decide (p < i) && isPow T j p
    | _ => false

theorem isPow_sound (T : Nat → Node) : ∀ (j i : Nat), isPow T j i = true → val T i = List.replicate (2 ^ j) .a
  | 0, i, h => by
    simp only [isPow, decide_eq_true_eq] at h
    exact val_of_gen T h
  | j + 1, i, h => by
    simp only [isPow] at h
    split at h
    · next p q e =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, hp⟩, h⟩ := h
      rw [val_of_cat T e hp hp, isPow_sound T j p h, List.replicate_append_replicate, Nat.pow_succ]
      congr 1; omega
    · cases h

/-- The node of the sections left after m ones. -/
def follow (E : Nat → Bool → Option (Nat × Bool)) : Nat → Nat → Option Nat
  | 0, i => some i
  | m + 1, i =>
    match E i true with
    | none => none
    | some (s, _) => follow E m s

theorem follow_sound (T : Nat → Node) (E : Nat → Bool → Option (Nat × Bool)) (N : Nat) (hok : okAll T E N = true)
    (hN : ∀ i x e, E i x = some e → i < N) : ∀ (m i s : Nat), follow E m i = some s →
    (trW (val T i) (List.replicate m true)).2 = val T s
  | 0, i, s, h => by cases h; rfl
  | m + 1, i, s, h => by
    simp only [follow] at h
    split at h
    · cases h
    · next s1 y e =>
      rw [List.replicate_succ]
      simp only [trW, entry_sound T E N hok hN i true s1 y e]
      exact follow_sound T E N hok hN m s1 s h

/-- The check: every entry is right, node r is `a^(2^j)`, and it leaves the single section g after m ones. -/
def good (t : Tab) (r j m : Nat) (g : Q) : Bool :=
  okAll t.T t.E (max t.e0.size t.e1.size) && isPow t.T j r &&
  match follow t.E m r with
  | none => false
  | some s => decide (t.T s = .gen g)

theorem good_sound (t : Tab) (r j m : Nat) (g : Q) (h : good t r j m g = true) :
    (trW (List.replicate (2 ^ j) .a) (List.replicate m true)).2 = [g] := by
  simp only [good, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split at h3
  · cases h3
  · next s e =>
    rw [← isPow_sound _ j r h2, follow_sound _ _ _ h1 t.E_lt m r s e]
    exact val_of_gen _ (of_decide_eq_true h3)

theorem row_sweeps (j m k : Nat) (g : Q) (tail : List Bool)
    (h : (trW (List.replicate (2 ^ j) .a) (List.replicate m true)).2 = [g]) (ht : (trW [g] tail).2 = []) :
    ∃ ys, sweeps (2 ^ j) (List.replicate (m + 3 * k) true ++ tail) = some ys := by
  refine ⟨(trW (List.replicate (2 ^ j) .a) (List.replicate (m + 3 * k) true ++ tail)).1, sweeps_of_trW _ _ _ ?_⟩
  refine Prod.ext rfl ?_
  show (trW _ _).2 = []
  rw [← List.replicate_append_replicate, List.append_assoc, trW_digits, h, trW_threes, ht]

/-! ## Making a table (nothing is proved about this) -/

structure B where
  nodes : Array Node
  e0 : Array Nat
  e1 : Array Nat
  cons : Std.HashMap UInt64 Nat

/-- The node for the word of p followed by the word of q (node 0 is the empty word). -/
def B.mk2 (b : B) (p q : Nat) : B × Nat :=
  if p == 0 then (b, q) else if q == 0 then (b, p) else
  let key := ((UInt64.ofNat p <<< 32) ||| UInt64.ofNat q) * 0x9E3779B97F4A7C15 -- odd factor: spreads the hash
  match b.cons[key]? with
  | some i => (b, i)
  | none =>
    let i := b.nodes.size
    let ⟨n, e0, e1, c⟩ := b
    (⟨n.push (.cat p q), e0.push 0, e1.push 0, c.insert key i⟩, i)

@[inline] def B.get (b : B) (i : Nat) (x : Bool) : Nat := if x then b.e1.getD i 0 else b.e0.getD i 0

def B.set (b : B) (i : Nat) (x : Bool) (v : Nat) : B :=
  let ⟨n, e0, e1, c⟩ := b
  if x then ⟨n, e0, e1.setIfInBounds i v, c⟩ else ⟨n, e0.setIfInBounds i v, e1, c⟩

/-- Fill the entries needed by the stack of (node, digit) pairs. -/
def B.fill : Nat → B → List (Nat × Bool) → B
  | 0, b, _ => b
  | _, b, [] => b
  | f + 1, b, (i, x) :: st =>
    if b.get i x != 0 then fill f b st else
    match b.nodes.getD i .eps with
    | .cat p q =>
      let u := b.get p x
      if u == 0 then fill f b ((p, x) :: (i, x) :: st) else
      let y := (u - 1) % 2 == 1
      let v := b.get q y
      if v == 0 then fill f b ((q, y) :: (i, x) :: st) else
      let (b, r) := b.mk2 ((u - 1) / 2) ((v - 1) / 2)
      fill f (b.set i x (2 * r + (v - 1) % 2 + 1)) st
    | _ => b

/-- Generators at nodes 1, 2, 3, then the squares, then m ones. -/
def build (j m : Nat) : Tab × Nat := Id.run do
  let mut b : B := ⟨#[.eps, .gen .a, .gen .b, .gen .c], #[1, 2, 4, 7], #[2, 5, 7, 4], ∅⟩
  let mut r := 1
  for _ in [0:j] do
    let (b', r') := b.mk2 r r
    b := b'; r := r'
  let mut s := r
  for _ in [0:m] do
    b := b.fill 1000000000000 [(s, true)]
    s := (b.get s true - 1) / 2
  return (⟨b.nodes, b.e0, b.e1⟩, r)

/-- Build a table for 2^j sweeps on m ones and check it. -/
def check (j m : Nat) (g : Q) : Bool :=
  let (t, r) := build j m
  good t r j m g

theorem check_sound (j m : Nat) (g : Q) (h : check j m g = true) :
    (trW (List.replicate (2 ^ j) .a) (List.replicate m true)).2 = [g] :=
  good_sound _ _ j m g h

/-! ## Steps -/

theorem sweep_six (n : Nat) (xs ys : List Bool) (h : carry .a xs = some ys) (R : Tape) :
    ∃ s, 6 * n ≤ s ∧ steps s (arrival (n + 1) xs R) = some (arrival (n + 2) ys R) := by
  have h1 := fwd_c1 (wall n) (cells xs R)
  obtain ⟨s2, h2⟩ := run .a xs ys h (true, true) [] (wall n) R
  have h3 := back_end n (cells ys R)
  rw [wall_snoc] at h3
  exact ⟨_, by omega, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- k + 1 sweeps that stop inside the digits take at least 3k(k + 1) steps. -/
theorem sweeps_long (k n : Nat) (xs ys : List Bool) (R : Tape) (h : sweeps (k + 1) xs = some ys) :
    ∃ s, 3 * (k * (k + 1)) + 6 * n * (k + 1) ≤ s ∧ steps s (arrival (n + 1) xs R) = some (arrival (n + 1 + (k + 1)) ys R) := by
  induction k generalizing n xs with
  | zero =>
    simp only [sweeps, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨ys1, h1, rfl⟩ := h
    obtain ⟨s, hs, e⟩ := sweep_six n xs ys1 h1 R
    exact ⟨s, by omega, e⟩
  | succ k ih =>
    rw [sweeps, Option.bind_eq_some_iff] at h
    obtain ⟨ys1, h1, h2⟩ := h
    obtain ⟨s1, hs1, e1⟩ := sweep_six n xs ys1 h1 R
    obtain ⟨s2, hs2, e2⟩ := ih (n + 1) ys1 h2
    refine ⟨s1 + s2, ?_, ?_⟩
    · have a1 : 6 * (n + 1) * (k + 1) = 6 * n * (k + 1) + 6 * (k + 1) := by
        rw [Nat.mul_add 6 n 1, Nat.add_mul]
      have a2 : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [Nat.mul_comm (k + 1) (k + 1 + 1), Nat.add_mul, Nat.add_mul]; omega
      have a3 : 6 * n * (k + 1 + 1) = 6 * n * (k + 1) + 6 * n := by rw [Nat.mul_succ]
      omega
    · have := steps_seq trans e1 e2
      rwa [show n + 1 + 1 + (k + 1) = n + 1 + (k + 1 + 1) by omega] at this

/-- After a conversion of a wall of n = m + 3k pairs: 2^j sweeps, at least 3·2^j·(2^j - 1) steps. -/
theorem row_steps (j m k : Nat) (g : Q) (xs : List Bool) (R : Tape) (h : check j m g = true)
    (ht : (trW [g] (false :: (cind .a xs ++ [true]))).2 = []) :
    ∃ s c, 3 * ((2 ^ j - 1) * 2 ^ j) ≤ s ∧ steps s (arrival 1 (convDigits (m + 3 * k) xs) R) = some c := by
  obtain ⟨ys, hy⟩ := row_sweeps j m k g _ (check_sound j m g h) ht
  have hp : 0 < 2 ^ j := Nat.pow_pos (by decide)
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ j = q + 1 := ⟨2 ^ j - 1, by omega⟩
  rw [hq] at hy ⊢
  obtain ⟨s, hs, e⟩ := sweeps_long q 0 _ ys R hy
  exact ⟨s, _, by simp only [Nat.add_sub_cancel]; omega, e⟩

end H74982

import Halting

/-! # 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA: how runs that run out change the digits in front

Digits only see the carries that arrive, not what stands to their right (`iter_front`).  A digit whose run is used up either joins
the digit in front of it (`merge_w0`) or stalls there and uses up the whole run in front, one pair of words every six carries, while
nothing further left changes (`stall`).  If the digit behind a stall is still a `T`, the stall ends in the shape `Stk`: this happens
after every overflow that leaves a run of exactly one pair with two digits behind it (`one_pair_stops`).  Kernel only. -/

namespace H153488

open TM Dig Top Res

/-- `n` carries into the digits `l`, as long as no carry gets through. -/
def feed : Nat → List Dig × Top → Option (List Dig × Top)
  | 0, x => some x
  | n + 1, (l, t) => match carry l t with
    | ok l' t' _ => feed n (l', t')
    | _ => none

theorem feed_ok {n : Nat} {l l' : List Dig} {t t' : Top} {d : Bool} (h : carry l t = ok l' t' d) :
    feed (n + 1) (l, t) = feed n (l', t') := by rw [feed, h]

theorem feed_add {n m : Nat} {x y : List Dig × Top} (h : feed n x = some y) : feed (n + m) x = feed m y := by
  induction n generalizing x with
  | zero => cases h; rw [Nat.zero_add]
  | succ n ih =>
    obtain ⟨l, t⟩ := x
    rw [show n + 1 + m = n + m + 1 by omega]
    rw [feed] at h ⊢
    split at h
    · exact ih h
    · cases h

/-! ## Digits do not see what is to their right -/

/-- Four samples are one carry into the digits behind the first digit. -/
theorem iter_four {z c : Nat} {l l' : List Dig} {t t' : Top} {d : Bool} (h : carry l t = ok l' t' d) :
    iter 4 (z, w0 (c + 1) :: l, t) = some (z + 2, w0 (if d then c else c + 1) :: l', t') := by
  cases d <;> simp [iter, next, carry, h, pass3, after]

theorem iter_add {n m : Nat} {x y : Nat × List Dig × Top} (h : iter n x = some y) : iter (n + m) x = iter m y := by
  induction n generalizing x with
  | zero => cases h; rw [Nat.zero_add]
  | succ n ih =>
    obtain ⟨z, l, t⟩ := x
    rw [show n + 1 + m = n + m + 1 by omega]
    rw [iter] at h ⊢
    cases e : next z l t with
    | none => rw [e] at h; cases h
    | some y => rw [e] at h; exact ih h

/-- While the first digit has a run left, the digits behind it change exactly as if carries were put in by hand. -/
theorem iter_front (n : Nat) {z c : Nat} {l l' : List Dig} {t t' : Top} (h : feed n (l, t) = some (l', t')) (hc : n ≤ c) :
    ∃ c', c ≤ c' + n ∧ iter (4 * n) (z, w0 (c + 1) :: l, t) = some (z + 2 * n, w0 (c' + 1) :: l', t') := by
  induction n generalizing z c l t with
  | zero => cases h; exact ⟨c, by omega, rfl⟩
  | succ n ih =>
    rw [feed] at h
    split at h
    · rename_i a b d e
      have g := iter_four (z := z) (c := c) e
      obtain ⟨k, hk, hn⟩ : ∃ k, (if d then c else c + 1) = k + 1 ∧ n ≤ k ∧ c ≤ k + 1 := by
        cases d
        · exact ⟨c, rfl, by omega, by omega⟩
        · exact ⟨c - 1, by simp only [ite_true]; omega, by omega, by omega⟩
      rw [hk] at g
      obtain ⟨c', h1, h2⟩ := ih (z := z + 2) h hn.1
      refine ⟨c', by omega, ?_⟩
      rw [show 4 * (n + 1) = 4 + 4 * n by omega, iter_add g, h2, show z + 2 + 2 * n = z + 2 * (n + 1) by omega]
    · cases h

/-! ## The two kinds of change -/

/-- First kind: the digit joins the W0 in front of it. -/
theorem merge_w0 (c : Nat) (l : List Dig) (t : Top) : carry (w1 0 :: w0 c :: l) t = ok (w0 (c + 1) :: l) t true := by rw [carry]

/-- Second kind: in front of a W2 the digit stays, and ... -/
theorem merge_w2 (c : Nat) (l : List Dig) (t : Top) : carry (w1 0 :: w2 c :: l) t = ok (w0 1 :: w1 c :: l) t true := by rw [carry]

/-- ... then it uses up the run in front of it, one pair of words every six carries; nothing further left changes. -/
theorem stall_one (c : Nat) (l : List Dig) (t : Top) : feed 6 (w0 1 :: w1 (c + 1) :: l, t) = some (w0 1 :: w1 c :: l, t) := by
  simp [feed, carry, pass3]

theorem stall (k c : Nat) (l : List Dig) (t : Top) :
    feed (6 * k) (w0 1 :: w1 (c + k) :: l, t) = some (w0 1 :: w1 c :: l, t) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 6 * (k + 1) = 6 + 6 * k by omega, show c + (k + 1) = c + k + 1 by omega, feed_add (stall_one (c + k) l t), ih]

/-! ## A stall in front of a T -/

/-- A stall whose left neighbour is still a `T` ends at an `S`. -/
theorem stall_T (c p : Nat) (l : List Dig) (t : Top) :
    feed (6 * c + 9) (w0 1 :: w1 c :: T p :: l, t) = some (w3 0 :: S p :: l, t) := by
  have h := stall c 0 (T p :: l) t
  rw [Nat.zero_add] at h
  rw [feed_add h]; simp [feed, carry, pass3]

theorem one_pair (p q : Nat) (l : List Dig) (t : Top) :
    feed (6 * p + 13) (T 1 :: U p :: U q :: l, t) = some (w3 0 :: S q :: l, t) := by
  have h : feed 4 (T 1 :: U p :: U q :: l, t) = some (w0 1 :: w1 p :: T q :: l, t) := by simp [feed, carry, pass3, passT]
  rw [show 6 * p + 13 = 4 + (6 * p + 9) by omega, feed_add h, stall_T]

/-- **After an overflow that leaves a run of exactly one pair of words, with two digits behind it and a long enough digit in front,
the digits reach the shape `Stk`** (unless the last of the three is an `S` without a run at the end `t0 0`, which is harmless). -/
theorem one_pair_stops {c p q : Nat} (z : Nat) (l : List Dig) (t : Top) (hc : 6 * p + 13 ≤ c) (hq : q ≠ 0 ∨ l ≠ []) :
    ∃ z' l', iter (4 * (6 * p + 13) + 4) (z, w3 c :: U 1 :: U p :: U q :: l, t) = some (z', l', t) ∧ Stk l' t := by
  have h1 : iter 1 (z, w3 c :: U 1 :: U p :: U q :: l, t) = some (z, w0 (c + 1) :: T 1 :: U p :: U q :: l, t) := by
    simp [iter, next, carry, pass3, after]
  obtain ⟨c', _, h2⟩ := iter_front (6 * p + 13) (z := z) (one_pair p q l t) hc
  have h3 : ∀ z, iter 3 (z, w0 (c' + 1) :: w3 0 :: S q :: l, t) = some (z + 2, w3 c' :: w3 0 :: S q :: l, t) := fun z => by
    simp [iter, next, carry, after]
  refine ⟨z + 2 * (6 * p + 13) + 2, w3 c' :: w3 0 :: S q :: l, ?_, Stk.w3 c' (Stk.w3 0 ?_)⟩
  · rw [show 4 * (6 * p + 13) + 4 = 1 + (4 * (6 * p + 13) + 3) by omega, iter_add h1, iter_add h2, h3]
  · match q, l, hq with
    | q + 1, l, _ => exact Stk.run q l t
    | 0, d :: l, _ => exact Stk.mid 0 d l t
    | 0, [], h => rcases h with h | h <;> exact absurd rfl h

#print axioms one_pair_stops

end H153488

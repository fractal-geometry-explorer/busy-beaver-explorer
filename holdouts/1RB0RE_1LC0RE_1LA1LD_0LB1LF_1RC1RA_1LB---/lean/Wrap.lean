import Drain

/-! # 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---: many drain trips at once

Count the blocks from the right end: position 0 is the last block.  In a stretch of plain drain trips the parities of
the blocks at positions `0 .. k-1` are a binary counter in disguise.  Read them as the number `sgx x true 0 k`
(bit `i` is 1 when the parity of block `i` equals bit `i-1`, with bit `-1` taken as 1).  Then every drain trip adds 1
to this number, and the head stops at the position given by its number of trailing ones (`tones`).  `drains` is the
result for any number of trips: the last block gains three copies per trip, and the block at position `q` loses one
copy for every trip that stops at position `q - 1`.  `wrap_overflow` and `wrap_rebuild_left` add the trip that
then reaches the first block.  After an overflow the old blocks stand behind separators 1, and a wrap is a run of
levels: `level` is the drains on the lowest `j` blocks followed by the trip that clears the 1 in front of block `j`,
after which the counter on `j + 1` blocks is 0.  Written by hand. -/

namespace H59536

open TM

/-- The blocks at positions `a, a+1, ..., a+m-1` (`x i` copies of `01` each), each with its separator 0 on the
left, then `L`. -/
def bt (x : Nat → Nat) : Nat → Nat → Tape → Tape
  | _, 0, L => L
  | a, m + 1, L => rep (x a) [true, false] (cons false (bt x (a + 1) m L))

/-- The blocks at positions `a .. a+m`, the last one followed directly by `L` (no separator). -/
def tl (x : Nat → Nat) (a m : Nat) (L : Tape) : Tape := bt x a m (rep (x (a + m)) [true, false] L)

/-- What follows the block at position `a` in `tl x a j L`. -/
def rst (x : Nat → Nat) (a : Nat) : Nat → Tape → Tape
  | 0, L => L
  | j + 1, L => cons false (tl x (a + 1) j L)

/-- The head back at the right end, with the blocks at positions `0 .. k` and then `L`.  In the middle of the tape
`L` starts with the separator of block `k`; at the left end it is `1` and blank tape. -/
def cfg (x : Nat → Nat) (k : Nat) (L : Tape) : Config :=
  ⟨cons true (cons true (cons false (cons false (tl x 0 k L)))), blank, .B⟩

/-- One drain trip that stops at position `p`: the last block gains three copies, the block at `p + 1` loses one. -/
def upd (x : Nat → Nat) (p : Nat) : Nat → Nat :=
  fun q => if q = 0 then x 0 + 3 else if q = p + 1 then x q - 1 else x q

theorem upd_other (x : Nat → Nat) (p i : Nat) (h0 : i ≠ 0) (h1 : i ≠ p + 1) : upd x p i = x i := by
  simp only [upd, if_neg h0, if_neg h1]

theorem OL_append (l : List Nat) (c : Nat) (X : Tape) :
    OL (l ++ [c]) X = rep (2 * c + 3) [true, false] (cons false (OL l X)) := by
  induction l generalizing X with
  | nil => rfl
  | cons a l ih => exact ih _

/-- The crossed blocks at positions `a .. a+j-1`, farthest first, as `OL` wants them. -/
def lst (x : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | a, j + 1 => lst x (a + 1) j ++ [(x a - 3) / 2]

theorem bt_OL (x : Nat → Nat) (X : Tape) : ∀ (j a : Nat), (∀ i, a ≤ i → i < a + j → x i % 2 = 1 ∧ 3 ≤ x i) →
    bt x a j X = OL (lst x a j) X := by
  intro j
  induction j with
  | zero => intro a _; rfl
  | succ j ih =>
    intro a h
    have ha := h a (Nat.le_refl a) (by omega)
    have e : 2 * ((x a - 3) / 2) + 3 = x a := by omega
    simp only [bt, lst, OL_append, e]
    rw [ih (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem bt_add (x : Nat → Nat) (L : Tape) : ∀ (j a m : Nat), bt x a (j + m) L = bt x a j (bt x (a + j) m L) := by
  intro j
  induction j with
  | zero => intro a m; simp [bt]
  | succ j ih =>
    intro a m
    rw [show j + 1 + m = (j + m) + 1 by omega]
    simp only [bt]
    rw [ih (a + 1) m, show a + 1 + j = a + (j + 1) by omega]

theorem bt_congr (x y : Nat → Nat) (L : Tape) : ∀ (m a : Nat), (∀ i, a ≤ i → i < a + m → x i = y i) →
    bt x a m L = bt y a m L := by
  intro m
  induction m with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a h
    simp only [bt]
    rw [h a (Nat.le_refl a) (by omega), ih (a + 1) (fun i h1 h2 => h i (by omega) (by omega))]

theorem tl_rst (x : Nat → Nat) (a j : Nat) (L : Tape) : tl x a j L = rep (x a) [true, false] (rst x a j L) := by
  cases j with
  | zero => simp [tl, bt, rst]
  | succ j => simp only [tl, bt, rst]; rw [show a + 1 + j = a + (j + 1) by omega]

theorem tl_split (x : Nat → Nat) (k p : Nat) (L : Tape) (hp : p ≤ k) : tl x 0 k L = bt x 0 p (tl x p (k - p) L) := by
  simp only [tl]
  have h := bt_add x (rep (x k) [true, false] L) p 0 (k - p)
  rw [show p + (k - p) = k by omega, Nat.zero_add] at h
  rw [Nat.zero_add, show p + (k - p) = k by omega, h]

theorem tl_succ (x : Nat → Nat) (a j : Nat) (L : Tape) :
    tl x a (j + 1) L = rep (x a) [true, false] (cons false (tl x (a + 1) j L)) := by
  simp only [tl, bt]; rw [show a + 1 + j = a + (j + 1) by omega]

theorem tl_congr (x y : Nat → Nat) (L : Tape) (a m : Nat) (h : ∀ i, a ≤ i → i ≤ a + m → x i = y i) :
    tl x a m L = tl y a m L := by
  simp only [tl]
  rw [h (a + m) (by omega) (Nat.le_refl _), bt_congr x y _ m a (fun i h1 h2 => h i h1 (by omega))]

theorem rst_congr (x y : Nat → Nat) (L : Tape) (a j : Nat) (h : ∀ i, a < i → i ≤ a + j → x i = y i) :
    rst x a j L = rst y a j L := by
  cases j with
  | zero => rfl
  | succ j => simp only [rst]; rw [tl_congr x y L (a + 1) j (fun i h1 h2 => h i (by omega) (by omega))]

/-- **One drain trip**, stopping at position `p < k`: the blocks before it are odd (at least 3 copies), the block at
`p` is even (at least 2) and the block at `p + 1` is not empty. -/
theorem trip_upd (x : Nat → Nat) (k p : Nat) (L : Tape) (hp : p < k)
    (hodd : ∀ i, i < p → x i % 2 = 1 ∧ 3 ≤ x i) (hev : x p % 2 = 0) (h2 : 2 ≤ x p) (h1 : 1 ≤ x (p + 1)) :
    Reach (cfg x k L) (cfg (upd x p) k L) := by
  have hsplit : ∀ y : Nat → Nat, tl y 0 k L
      = bt y 0 p (rep (y p) [true, false] (cons false (rep (y (p + 1)) [true, false]
          (rst y (p + 1) (k - p - 1) L)))) := by
    intro y
    rw [tl_split y k p L (by omega), show k - p = (k - p - 1) + 1 by omega]
    rw [tl_succ, tl_rst, show k - p - 1 + 1 - 1 = k - p - 1 by omega]
  have hrest : rst (upd x p) (p + 1) (k - p - 1) L = rst x (p + 1) (k - p - 1) L :=
    rst_congr _ _ L _ _ (fun i h1 _ => upd_other x p i (by omega) (by omega))
  have u1 : upd x p (p + 1) = x (p + 1) - 1 := by simp [upd]
  have up : upd x p p = if p = 0 then x 0 + 3 else x p := by
    simp only [upd]; split <;> simp_all
  simp only [cfg]
  rw [hsplit x, hsplit (upd x p), hrest, u1]
  have ep : 2 * ((x p - 2) / 2) + 2 = x p := by omega
  have ed : x (p + 1) - 1 + 1 = x (p + 1) := by omega
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · subst h0
    have h := drain_even ((x 0 - 2) / 2) (x 1 - 1) (rst x (0 + 1) (k - 0 - 1) L)
    rw [ep, ed, show 2 * ((x 0 - 2) / 2) + 5 = x 0 + 3 by omega] at h
    simp only [bt]
    rw [up]
    simpa using h
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have h0 := hodd 0 (by omega)
    have hcs : ∀ y : Nat → Nat, (∀ i, 1 ≤ i → i < 1 + p' → y i = x i) → ∀ Y : Tape,
        bt y 0 (p' + 1) Y = rep (y 0) [true, false] (cons false (OL (lst x 1 p') Y)) := by
      intro y hy Y
      simp only [bt]
      rw [bt_congr y x Y p' 1 hy, bt_OL x Y p' 1 (fun i h1 h2 => hodd i (by omega))]
    rw [hcs x (fun _ _ _ => rfl), hcs (upd x (p' + 1)) (fun i h1 h2 => upd_other x (p' + 1) i (by omega) (by omega))]
    have h := drain_odd (lst x 1 p') ((x 0 - 3) / 2) ((x (p' + 1) - 2) / 2) (x (p' + 1 + 1) - 1)
      (rst x (p' + 1 + 1) (k - (p' + 1) - 1) L)
    rw [ep, ed, show 2 * ((x 0 - 3) / 2) + 3 = x 0 by omega, show 2 * ((x 0 - 3) / 2) + 6 = x 0 + 3 by omega] at h
    have u0 : upd x (p' + 1) 0 = x 0 + 3 := by simp [upd]
    rw [u0, up, if_neg (by omega)]
    exact h

/-! ## The counter -/

/-- The number read off the parities of the blocks at positions `a .. a+m-1`; `prev` is the bit below. -/
def sgx (x : Nat → Nat) : Bool → Nat → Nat → Nat
  | _, _, 0 => 0
  | prev, a, m + 1 => (decide (x a % 2 = 1) == prev).toNat + 2 * sgx x (decide (x a % 2 = 1) == prev) (a + 1) m

theorem sgx_congr (x y : Nat → Nat) : ∀ (m a : Nat) (prev : Bool), (∀ i, a ≤ i → i < a + m → x i % 2 = y i % 2) →
    sgx x prev a m = sgx y prev a m := by
  intro m
  induction m with
  | zero => intro a prev _; rfl
  | succ m ih =>
    intro a prev h
    simp only [sgx]
    rw [h a (Nat.le_refl a) (by omega), ih (a + 1) _ (fun i h1 h2 => h i (by omega) (by omega))]

theorem pw (p S : Nat) : 2 ^ (p + 1) * S = 2 * (2 ^ p * S) := by
  rw [Nat.pow_succ, Nat.mul_comm (2 ^ p) 2, Nat.mul_assoc]

theorem pw1 (p : Nat) : 2 ^ (p + 1) = 2 * 2 ^ p := by
  rw [Nat.pow_succ, Nat.mul_comm]

theorem ar_ones (p S : Nat) : 1 + 2 * (2 ^ p - 1 + 2 ^ (p + 1) * S) = 2 ^ (p + 1) - 1 + 2 ^ (p + 1 + 1) * S := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [pw (p + 1) S, pw p S, pw1 p]
  omega

theorem ar_zeros (p S : Nat) : 0 + 2 * (2 ^ p + 2 ^ (p + 1) * S) = 2 ^ (p + 1) + 2 ^ (p + 1 + 1) * S := by
  rw [pw (p + 1) S, pw p S, pw1 p]
  omega

theorem ar_trip (p S : Nat) : 0 + 2 * (2 ^ p + 2 ^ (p + 1) * S) = 2 ^ (p + 1) - 1 + 2 ^ (p + 1 + 1) * S + 1 := by
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [pw (p + 1) S, pw p S, pw1 p]
  omega

theorem ones_run (x : Nat → Nat) : ∀ (p a m : Nat), (∀ i, i < p → x (a + i) % 2 = 1) → x (a + p) % 2 = 0 → p < m →
    sgx x true a m = 2 ^ p - 1 + 2 ^ (p + 1) * sgx x false (a + p + 1) (m - p - 1) := by
  intro p
  induction p with
  | zero =>
    intro a m _ he hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hb : decide (x a % 2 = 1) = false := by simp at he ⊢; omega
    simp [sgx, hb]
  | succ p ih =>
    intro a m ho he hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hb : decide (x a % 2 = 1) = true := by simpa using ho 0 (by omega)
    have := ih (a + 1) m (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using ho (i + 1) (by omega))
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using he) (by omega)
    simp only [sgx, hb]
    rw [show (true == true) = true from rfl, this, show a + 1 + p + 1 = a + (p + 1) + 1 by omega, show m - p - 1 = m + 1 - (p + 1) - 1 by omega]
    exact ar_ones p _

theorem zeros_run (x : Nat → Nat) : ∀ (p a m : Nat), (∀ i, i < p → x (a + i) % 2 = 1) → x (a + p) % 2 = 0 → p < m →
    sgx x false a m = 2 ^ p + 2 ^ (p + 1) * sgx x true (a + p + 1) (m - p - 1) := by
  intro p
  induction p with
  | zero =>
    intro a m _ he hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hb : decide (x a % 2 = 1) = false := by simp at he ⊢; omega
    simp [sgx, hb]
  | succ p ih =>
    intro a m ho he hm
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hb : decide (x a % 2 = 1) = true := by simpa using ho 0 (by omega)
    have := ih (a + 1) m (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using ho (i + 1) (by omega))
      (by simpa [Nat.add_assoc, Nat.add_comm 1] using he) (by omega)
    simp only [sgx, hb]
    rw [show (true == false) = false from rfl, this, show a + 1 + p + 1 = a + (p + 1) + 1 by omega,
      show m - p - 1 = m + 1 - (p + 1) - 1 by omega]
    exact ar_zeros p _

theorem all_ones (x : Nat → Nat) : ∀ (m a : Nat), (∀ i, i < m → x (a + i) % 2 = 1) → sgx x true a m = 2 ^ m - 1 := by
  intro m
  induction m with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a ho
    have hb : decide (x a % 2 = 1) = true := by simpa using ho 0 (by omega)
    simp only [sgx, hb]
    rw [show (true == true) = true from rfl,
      ih (a + 1) (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using ho (i + 1) (by omega))]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pw1 m, show true.toNat = 1 from rfl]
    omega

/-- Changing the parity of the first block is the same as changing the bit below it. -/
theorem flip_head (x y : Nat → Nat) (prev : Bool) : ∀ (m a : Nat), (m = 0 ∨ x a % 2 ≠ y a % 2) →
    (∀ i, a < i → i < a + m → x i % 2 = y i % 2) → sgx y prev a m = sgx x (!prev) a m := by
  intro m a h0 h
  cases m with
  | zero => rfl
  | succ m =>
    have hne : x a % 2 ≠ y a % 2 := by omega
    have hs : (decide (y a % 2 = 1) == prev) = (decide (x a % 2 = 1) == !prev) := by
      cases prev <;> by_cases hx : x a % 2 = 1 <;> simp [hx] <;> omega
    simp only [sgx]
    rw [hs, sgx_congr y x m (a + 1) _ (fun i h1 h2 => (h i (by omega) (by omega)).symm)]

/-- The number of trailing ones. -/
def tones (n : Nat) : Nat := if n % 2 = 1 then tones (n / 2) + 1 else 0
termination_by n
decreasing_by omega

theorem tones_eq (S : Nat) : ∀ p : Nat, tones (2 ^ p - 1 + 2 ^ (p + 1) * S) = p := by
  intro p
  induction p with
  | zero =>
    rw [tones]
    simp only [Nat.pow_zero, Nat.zero_add, Nat.sub_self, Nat.pow_one]
    rw [if_neg (by omega)]
  | succ p ih =>
    rw [tones, ← ar_ones p S]
    rw [if_pos (by omega), show (1 + 2 * (2 ^ p - 1 + 2 ^ (p + 1) * S)) / 2 = 2 ^ p - 1 + 2 ^ (p + 1) * S by omega, ih]

/-- **One trip on the number**: if the blocks below position `p` are odd and the one at `p` is even, the trip that
stops there adds 1 to the number, and `p` is its number of trailing ones. -/
theorem sig_upd (x : Nat → Nat) (k p : Nat) (hp : p < k) (hodd : ∀ i, i < p → x i % 2 = 1) (hev : x p % 2 = 0)
    (h1 : 1 ≤ x (p + 1)) :
    sgx (upd x p) true 0 k = sgx x true 0 k + 1 ∧ tones (sgx x true 0 k) = p := by
  have hs := ones_run x p 0 k (by simpa using hodd) (by simpa using hev) hp
  simp only [Nat.zero_add] at hs
  have hflip : sgx (upd x p) true (p + 1) (k - p - 1) = sgx x false (p + 1) (k - p - 1) := by
    have := flip_head x (upd x p) true (k - p - 1) (p + 1)
      (by right; rw [show upd x p (p + 1) = x (p + 1) - 1 by simp [upd]]; omega)
      (fun i h1 h2 => by rw [upd_other x p i (by omega) (by omega)])
    simpa using this
  obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  refine ⟨?_, by rw [hs]; exact tones_eq _ p⟩
  rcases Nat.eq_zero_or_pos p with h0 | hpos
  · subst h0
    have hb : decide (upd x 0 0 % 2 = 1) = true := by simp [upd]; omega
    have e : sgx (upd x 0) true 0 (m + 1) = 1 + 2 * sgx (upd x 0) true 1 m := by simp [sgx, hb]
    have : sgx (upd x 0) true 1 m = sgx x false 1 m := by simpa using hflip
    rw [e, this, hs]
    simp
    omega
  · obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
    have hb : decide (upd x (p' + 1) 0 % 2 = 1) = false := by
      have := hodd 0 (by omega); simp [upd]; omega
    have e : sgx (upd x (p' + 1)) true 0 (m + 1) = 0 + 2 * sgx (upd x (p' + 1)) false 1 m := by simp [sgx, hb]
    have hz := zeros_run (upd x (p' + 1)) p' 1 m
      (fun i hi => by rw [upd_other x (p' + 1) (1 + i) (by omega) (by omega)]; exact hodd (1 + i) (by omega))
      (by rw [upd_other x (p' + 1) (1 + p') (by omega) (by omega)]; simpa [Nat.add_comm] using hev) (by omega)
    rw [e, hz, show 1 + p' + 1 = p' + 1 + 1 by omega, show m - p' - 1 = m + 1 - (p' + 1) - 1 by omega, hflip, hs]
    exact ar_trip p' _

/-! ## Many trips -/

/-- How many of the trips number `s, s+1, ..., s+n-1` stop at position `q`. -/
def D (s q n : Nat) : Nat := ((List.range n).filter (fun t => tones (s + t) == q)).length

theorem D_succ (s q n : Nat) : D s q (n + 1) = D s q n + if tones (s + n) = q then 1 else 0 := by
  simp only [D, List.range_succ, List.filter_append, List.length_append]
  by_cases h : tones (s + n) = q <;> simp [h, List.filter_cons]

theorem D_mono (s q n : Nat) : ∀ N, n ≤ N → D s q n ≤ D s q N := by
  intro N hN
  induction N with
  | zero => rw [Nat.le_zero.mp hN]; exact Nat.le_refl _
  | succ N ih =>
    rcases Nat.lt_or_ge n (N + 1) with h | h
    · rw [D_succ]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
    · rw [show n = N + 1 by omega]; exact Nat.le_refl _

theorem first_even (y : Nat → Nat) : ∀ n, (∃ p, p < n ∧ y p % 2 = 0) →
    ∃ p, p < n ∧ y p % 2 = 0 ∧ ∀ i, i < p → y i % 2 = 1 := by
  intro n
  induction n with
  | zero => intro ⟨p, hp, _⟩; omega
  | succ n ih =>
    intro ⟨p, hp, he⟩
    by_cases h : ∃ q, q < n ∧ y q % 2 = 0
    · obtain ⟨q, hq, h1, h2⟩ := ih h; exact ⟨q, by omega, h1, h2⟩
    · have hpn : p = n := by
        apply Classical.byContradiction; intro hne; exact h ⟨p, by omega, he⟩
      subst hpn
      exact ⟨p, hp, he, fun i hi => by
        have : ¬ (i < p ∧ y i % 2 = 0) := fun h' => h ⟨i, h'⟩
        omega⟩

/-- The blocks after `n` drain trips from `x`, where `s` is the number of `x`. -/
def X (x : Nat → Nat) (k s n : Nat) : Nat → Nat := fun q =>
  if q = 0 then x 0 + 3 * n else if q ≤ k then x q - D s (q - 1) n else x q

/-- **Many drain trips.**  Let `s` be the number of the blocks at positions `0 .. k-1`.  If `s + N < 2^k` (no trip
of the stretch reaches the block at position `k`), the last block has at least 2 copies, every block at positions
`1 .. k-1` keeps at least 2 and the block at position `k` at least 1, then `N` trips lead from `x` to `X x k s N`:
the last block has gained `3N`, and the block at position `q` has lost one copy for each of the trips number
`s, ..., s+N-1` with `q - 1` trailing ones. -/
theorem drains_both (x : Nat → Nat) (k N : Nat) (L : Tape) (hN : sgx x true 0 k + N < 2 ^ k) (h0 : 2 ≤ x 0)
    (hin : ∀ q, 1 ≤ q → q < k → 2 + D (sgx x true 0 k) (q - 1) N ≤ x q)
    (hk : 1 + D (sgx x true 0 k) (k - 1) N ≤ x k) :
    sgx (X x k (sgx x true 0 k) N) true 0 k = sgx x true 0 k + N ∧
      Reach (cfg x k L) (cfg (X x k (sgx x true 0 k) N) k L) := by
  generalize hs : sgx x true 0 k = s at hN hin hk ⊢
  have key : ∀ n, n ≤ N → sgx (X x k s n) true 0 k = s + n ∧ Reach (cfg x k L) (cfg (X x k s n) k L) := by
    intro n
    induction n with
    | zero =>
      intro _
      have e : X x k s 0 = x := by
        funext q; simp only [X]; split
        · subst_vars; simp
        · split <;> simp [D]
      rw [e, hs]; exact ⟨rfl, Reach.refl _⟩
    | succ n ih =>
      intro hn
      obtain ⟨hsig, hreach⟩ := ih (by omega)
      let y := X x k s n
      -- the block where the trip stops
      have hex : ∃ p, p < k ∧ y p % 2 = 0 := by
        apply Classical.byContradiction
        intro hne
        have := all_ones y k 0 (fun i hi => by
          have : ¬ (i < k ∧ y i % 2 = 0) := fun h => hne ⟨i, h⟩
          simp only [Nat.zero_add]; omega)
        change sgx (X x k s n) true 0 k = 2 ^ k - 1 at this
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        generalize 2 ^ k = K at *
        omega
      obtain ⟨p, hpk, hpe, hmin⟩ := first_even y k hex
      have hp : p < k ∧ y p % 2 = 0 := ⟨hpk, hpe⟩
      -- sizes
      have ysz : ∀ q, q < k → 2 ≤ y q := by
        intro q hq
        simp only [y, X]
        split
        · omega
        · rw [if_pos (by omega)]
          have := hin q (by omega) hq
          have := D_mono s (q - 1) n N (by omega)
          omega
      have ysz1 : 1 ≤ y (p + 1) := by
        rcases Nat.lt_or_ge (p + 1) k with h | h
        · exact Nat.le_trans (by omega) (ysz _ h)
        · have hpk : p + 1 = k := by omega
          simp only [y, X, if_neg (by omega : p + 1 ≠ 0), if_pos (by omega : p + 1 ≤ k)]
          simp only [Nat.add_sub_cancel]
          rw [show k - 1 = p by omega, ← hpk] at hk
          have := D_mono s p n N (by omega)
          omega
      obtain ⟨hsig', htones⟩ := sig_upd y k p hp.1 hmin hp.2 ysz1
      rw [hsig] at hsig' htones
      have hstep : X x k s (n + 1) = upd y p := by
        funext q
        simp only [X, upd, y]
        by_cases q0 : q = 0
        · subst q0; simp; omega
        · rw [if_neg q0, if_neg q0]
          by_cases qp : q = p + 1
          · subst qp
            rw [if_pos rfl, if_pos (by omega : p + 1 ≤ k), if_pos (by omega : p + 1 ≤ k), D_succ, if_pos (by simpa using htones)]
            simp only [if_neg (show p + 1 ≠ 0 by omega)]
            omega
          · rw [if_neg qp]
            split
            · rw [D_succ, if_neg (by omega)]; simp
            · rfl
      refine ⟨by rw [hstep, hsig']; omega, ?_⟩
      rw [hstep]
      exact hreach.trans (trip_upd y k p L hp.1 (fun i hi => ⟨hmin i hi, by
        have := ysz i (by omega); have := hmin i hi; omega⟩) hp.2 (ysz p hp.1) ysz1)
  exact key N (Nat.le_refl N)

theorem drains (x : Nat → Nat) (k N : Nat) (L : Tape) (hN : sgx x true 0 k + N < 2 ^ k) (h0 : 2 ≤ x 0)
    (hin : ∀ q, 1 ≤ q → q < k → 2 + D (sgx x true 0 k) (q - 1) N ≤ x q)
    (hk : 1 + D (sgx x true 0 k) (k - 1) N ≤ x k) :
    Reach (cfg x k L) (cfg (X x k (sgx x true 0 k) N) k L) := (drains_both x k N L hN h0 hin hk).2




/-! ## One wrap of the counter -/

theorem sgx_full (y : Nat → Nat) : ∀ (m a : Nat), sgx y true a m = 2 ^ m - 1 → ∀ i, i < m → y (a + i) % 2 = 1 := by
  intro m
  induction m with
  | zero => intro a _ i hi; omega
  | succ m ih =>
    intro a h i hi
    have hp1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [pw1] at h
    by_cases hb : y a % 2 = 1
    · have hb' : decide (y a % 2 = 1) = true := by simpa using hb
      simp only [sgx, hb'] at h
      rw [show (true == true) = true from rfl, show true.toNat = 1 from rfl] at h
      have h' : sgx y true (a + 1) m = 2 ^ m - 1 := by omega
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · subst h0; simpa using hb
      · have := ih (a + 1) h' (i - 1) (by omega)
        rwa [show a + 1 + (i - 1) = a + i by omega] at this
    · have hb' : decide (y a % 2 = 1) = false := by simpa using hb
      simp only [sgx, hb'] at h
      rw [show (false == true) = false from rfl, show false.toNat = 0 from rfl] at h
      omega

/-- The drains of a whole wrap, starting at the left end: `N` trips take the number of the blocks at positions
`0 .. k-1` up to `2^k - 1`, so that afterwards they are all odd; the first block (position `k`) comes next. -/
theorem wrap_drains (x : Nat → Nat) (k N : Nat) {L : Tape} (hN : sgx x true 0 k + N = 2 ^ k - 1) (h0 : 2 ≤ x 0)
    (hin : ∀ q, 1 ≤ q → q < k → 2 + D (sgx x true 0 k) (q - 1) N ≤ x q)
    (hk : 1 + D (sgx x true 0 k) (k - 1) N ≤ x k) :
    Reach (cfg x k L) (cfg (X x k (sgx x true 0 k) N) k L) ∧
      ∀ i, i < k → X x k (sgx x true 0 k) N i % 2 = 1 ∧ 3 ≤ X x k (sgx x true 0 k) N i := by
  have hp1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  refine ⟨drains x k N _ (by omega) h0 hin hk, ?_⟩
  -- the number after the trips, from the proof of `drains`: it is s + N
  have hs : sgx (X x k (sgx x true 0 k) N) true 0 k = 2 ^ k - 1 := by
    rw [← hN]; exact (drains_both x k N blank (by omega) h0 hin hk).1
  intro i hi
  have ho := sgx_full _ k 0 hs i hi
  simp only [Nat.zero_add] at ho
  refine ⟨ho, ?_⟩
  have : 2 ≤ X x k (sgx x true 0 k) N i := by
    simp only [X]
    split
    · omega
    · rw [if_pos (by omega)]; have := hin i (by omega) hi; omega
  omega

/-- The blocks at the left end, read as the list that `overflow` and `rebuild_left` take. -/
theorem left_form (z : Nat → Nat) (k : Nat) (hk : 1 ≤ k) (hodd : ∀ i, i < k → z i % 2 = 1 ∧ 3 ≤ z i) :
    tl z 0 k (cons true blank) = rep (2 * ((z 0 - 3) / 2) + 3) [true, false]
      (cons false (OL (lst z 1 (k - 1)) (rep (z k) [true, false] (cons true blank)))) := by
  have h0 := hodd 0 (by omega)
  rw [show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega, show k = (k - 1) + 1 by omega, tl_succ]
  simp only [tl]
  rw [show 1 + (k - 1) = k - 1 + 1 by omega, bt_OL z _ (k - 1) 1 (fun i h1 h2 => hodd i (by omega))]
  rw [show k - 1 + 1 - 1 = k - 1 by omega]

/-- **One wrap ending in an overflow.**  At the left end (the first block, at position `k ≥ 1`, has a 1 and blank
tape on its left), `N = 2^k - 1 - s` drain trips make every block but the first odd; if the first block is then odd
too (at least 3 copies), the next trip is the overflow: a new last block of 2 copies, the old blocks behind
separators 1, and two more copies in the first block. -/
theorem wrap_overflow (x : Nat → Nat) (k N : Nat) (hk1 : 1 ≤ k) (hN : sgx x true 0 k + N = 2 ^ k - 1)
    (h0 : 2 ≤ x 0) (hin : ∀ q, 1 ≤ q → q < k → 2 + D (sgx x true 0 k) (q - 1) N ≤ x q)
    (hk : 1 + D (sgx x true 0 k) (k - 1) N ≤ x k)
    (hf : X x k (sgx x true 0 k) N k % 2 = 1) (hf3 : 3 ≤ X x k (sgx x true 0 k) N k) :
    Reach (cfg x k (cons true blank))
      ⟨cons true (cons true (cons false (cons false (rep 2 [true, false] (cons false
        (rep (X x k (sgx x true 0 k) N 0) [true, false] (cons true (OL1 (lst (X x k (sgx x true 0 k) N) 1 (k - 1))
          (rep (X x k (sgx x true 0 k) N k + 2) [true, false] (cons true blank)))))))))), blank, .B⟩ := by
  obtain ⟨hr, hodd⟩ := wrap_drains x k N (L := cons true blank) hN h0 hin hk
  generalize X x k (sgx x true 0 k) N = z at hr hodd hf hf3 ⊢
  refine hr.trans ?_
  have h00 := hodd 0 (by omega)
  have h := overflow (lst z 1 (k - 1)) ((z 0 - 3) / 2) ((z k - 3) / 2)
  rw [show 2 * ((z k - 3) / 2) + 3 = z k by omega, show 2 * ((z k - 3) / 2) + 5 = z k + 2 by omega,
    show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega] at h
  simp only [cfg]
  rw [left_form z k hk1 hodd, show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega]
  exact h

/-- **One wrap ending in a rebuild at the left end.**  As `wrap_overflow`, but the first block is even (at least 2
copies) when the counter arrives: it gains one copy and gets a new first block `1 01` in front of it. -/
theorem wrap_rebuild_left (x : Nat → Nat) (k N : Nat) (hk1 : 1 ≤ k) (hN : sgx x true 0 k + N = 2 ^ k - 1)
    (h0 : 2 ≤ x 0) (hin : ∀ q, 1 ≤ q → q < k → 2 + D (sgx x true 0 k) (q - 1) N ≤ x q)
    (hk : 1 + D (sgx x true 0 k) (k - 1) N ≤ x k)
    (hf : X x k (sgx x true 0 k) N k % 2 = 0) (hf2 : 2 ≤ X x k (sgx x true 0 k) N k) :
    Reach (cfg x k (cons true blank))
      ⟨cons true (cons true (cons false (cons false (rep 2 [true, false] (cons false
        (rep (X x k (sgx x true 0 k) N 0) [true, false] (cons true (OL1 (lst (X x k (sgx x true 0 k) N) 1 (k - 1))
          (rep (X x k (sgx x true 0 k) N k + 1) [true, false]
            (cons true (cons true (cons false (cons true blank))))))))))))), blank, .B⟩ := by
  obtain ⟨hr, hodd⟩ := wrap_drains x k N (L := cons true blank) hN h0 hin hk
  generalize X x k (sgx x true 0 k) N = z at hr hodd hf hf2 ⊢
  refine hr.trans ?_
  have h00 := hodd 0 (by omega)
  have h := rebuild_left (lst z 1 (k - 1)) ((z 0 - 3) / 2) ((z k - 2) / 2)
  rw [show 2 * ((z k - 2) / 2) + 2 = z k by omega, show 2 * ((z k - 2) / 2) + 3 = z k + 1 by omega,
    show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega] at h
  simp only [cfg]
  rw [left_form z k hk1 hodd, show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega]
  exact h


/-! ## Levels: the separators 1 left by an overflow or a rebuild

After an overflow every old block stands behind a separator 1.  The counter then runs on the blocks at positions
`0 .. j-1` only; when it is full, the next trip stops at the 1 in front of block `j`, clears it, and the counter
starts again from 0 on `j + 1` blocks.  So a wrap after an overflow is a run of levels `j = 1, 2, ...`, level `j`
being `2^j - 1 - s` drains (`s = 0` from the second level on) and one clearing trip (`drain2` or `drain_odd1`). -/

/-- The blocks at positions `0 .. j-1` behind separators 0, block `j` behind a separator 1, block `j+1` (`x (j+1)`
copies) and then `L`. -/
def cfg1 (x : Nat → Nat) (j : Nat) (L : Tape) : Config := cfg x j (cons true (rep (x (j + 1)) [true, false] L))

/-- The clearing trip at position `j`: block `j` gains a copy if it was even, block `j + 1` loses two copies if
block `j` was even and one if it was odd, and the last block gains three. -/
def clr (z : Nat → Nat) (j : Nat) : Nat → Nat := fun q =>
  z q - (if q = j + 1 then (if z j % 2 = 0 then 2 else 1) else 0) + (if q = j ∧ z j % 2 = 0 then 1 else 0)
    + (if q = 0 then 3 else 0)

theorem clr_other (z : Nat → Nat) (j q : Nat) (h0 : q ≠ 0) (h1 : q ≠ j) (h2 : q ≠ j + 1) : clr z j q = z q := by
  simp [clr, h0, h1, h2]

/-- **The clearing trip.**  The blocks below position `j` are odd (at least 3 copies), block `j` stands behind a
separator 1, and block `j + 1` has at least 2 copies (at least 1 if block `j` is odd; block `j` itself at least 2,
or at least 3 if it is odd and `j ≥ 1`). -/
theorem clear_trip (z : Nat → Nat) (j : Nat) (L : Tape) (hodd : ∀ i, i < j → z i % 2 = 1 ∧ 3 ≤ z i)
    (hj : 2 ≤ z j) (hj3 : 1 ≤ j → z j % 2 = 1 → 3 ≤ z j)
    (hn : (if z j % 2 = 0 then 2 else 1) ≤ z (j + 1)) :
    Reach (cfg z j (cons true (rep (z (j + 1)) [true, false] L))) (cfg (clr z j) (j + 1) L) := by
  simp only [cfg]
  have e1 : clr z j (j + 1) = z (j + 1) - (if z j % 2 = 0 then 2 else 1) := by simp [clr]
  rcases Nat.eq_zero_or_pos j with h0 | hpos
  · subst h0
    rw [tl_succ (clr z 0) 0 0]
    simp only [tl, bt, Nat.zero_add] at e1 hn ⊢
    rw [e1]
    by_cases he : z 0 % 2 = 0
    · rw [if_pos he] at hn ⊢
      have h := drain2_last ((z 0 - 2) / 2) (z 1 - 2) L
      rw [show 2 * ((z 0 - 2) / 2) + 2 = z 0 by omega, show z 1 - 2 + 2 = z 1 by omega,
        show 2 * ((z 0 - 2) / 2) + 6 = clr z 0 0 by simp [clr, he]; omega] at h
      exact h
    · rw [if_neg he] at hn ⊢
      have h := drain_odd1_last ((z 0 - 3) / 2) (z 1 - 1) L
      rw [show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega, show z 1 - 1 + 1 = z 1 by omega,
        show 2 * ((z 0 - 3) / 2) + 6 = clr z 0 0 by simp [clr, he]; omega] at h
      exact h
  · obtain ⟨p, rfl⟩ : ∃ p, j = p + 1 := ⟨j - 1, by omega⟩
    have h00 := hodd 0 (by omega)
    have c0 : clr z (p + 1) 0 = z 0 + 3 := by simp [clr]
    have cj : clr z (p + 1) (p + 1) = z (p + 1) + (if z (p + 1) % 2 = 0 then 1 else 0) := by
      by_cases he : z (p + 1) % 2 = 0 <;> simp [clr, he]
    rw [tl_succ z 0 p, tl_succ (clr z (p + 1)) 0 (p + 1)]
    simp only [Nat.zero_add]
    -- the tape before: block 0, the odd blocks 1 .. p, block p+1 behind 1
    have hb : tl z 1 p (cons true (rep (z (p + 1 + 1)) [true, false] L))
        = OL (lst z 1 p) (rep (z (p + 1)) [true, false] (cons true (rep (z (p + 1 + 1)) [true, false] L))) := by
      simp only [tl]
      rw [bt_OL z _ p 1 (fun i h1 h2 => hodd i (by omega)), show 1 + p = p + 1 by omega]
    -- the tape after
    have ha : tl (clr z (p + 1)) 1 (p + 1) L
        = OL (lst z 1 p) (rep (clr z (p + 1) (p + 1)) [true, false] (cons false
            (rep (clr z (p + 1) (p + 1 + 1)) [true, false] L))) := by
      simp only [tl]
      rw [bt_add, show 1 + p = p + 1 by omega]
      simp only [bt]
      rw [bt_congr (clr z (p + 1)) z _ p 1 (fun i h1 h2 => clr_other z (p + 1) i (by omega) (by omega) (by omega)),
        bt_OL z _ p 1 (fun i h1 h2 => hodd i (by omega)), show p + 1 + 1 = 1 + (p + 1) by omega]
    rw [hb, ha, c0, cj, e1]
    by_cases he : z (p + 1) % 2 = 0
    · simp only [if_pos he] at hn ⊢
      have h := drain2 (lst z 1 p) ((z 0 - 3) / 2) ((z (p + 1) - 2) / 2) (z (p + 1 + 1) - 2) L
      rw [show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega, show 2 * ((z 0 - 3) / 2) + 6 = z 0 + 3 by omega,
        show 2 * ((z (p + 1) - 2) / 2) + 2 = z (p + 1) by omega, show 2 * ((z (p + 1) - 2) / 2) + 3 = z (p + 1) + 1 by omega,
        show z (p + 1 + 1) - 2 + 2 = z (p + 1 + 1) by omega] at h
      exact h
    · simp only [if_neg he] at hn ⊢
      have h3 := hj3 (by omega) (by omega)
      have h := drain_odd1 (lst z 1 p) ((z 0 - 3) / 2) ((z (p + 1) - 3) / 2) (z (p + 1 + 1) - 1) L
      rw [show 2 * ((z 0 - 3) / 2) + 3 = z 0 by omega, show 2 * ((z 0 - 3) / 2) + 6 = z 0 + 3 by omega,
        show 2 * ((z (p + 1) - 3) / 2) + 3 = z (p + 1) by omega, show z (p + 1 + 1) - 1 + 1 = z (p + 1 + 1) by omega] at h
      rw [Nat.add_zero]
      exact h

theorem sgx_zero (y : Nat → Nat) : ∀ (m a : Nat), (∀ i, i < m → y (a + i) % 2 = 1) → sgx y false a m = 0 := by
  intro m
  induction m with
  | zero => intro a _; rfl
  | succ m ih =>
    intro a h
    have hb : decide (y a % 2 = 1) = true := by simpa using h 0 (by omega)
    simp only [sgx, hb]
    rw [show (true == false) = false from rfl,
      ih (a + 1) (fun i hi => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (i + 1) (by omega))]
    rfl

/-- **One level.**  With the counter on the blocks at positions `0 .. j-1` at `s`, the next `2^j - 1 - s` trips
are drains and the one after clears the separator 1 in front of block `j`.  Afterwards block `j` stands behind a
separator 0 and the counter on the blocks at positions `0 .. j` is 0 again. -/
theorem level (x : Nat → Nat) (j N : Nat) (L : Tape) (hN : sgx x true 0 j + N = 2 ^ j - 1)
    (h0 : 2 ≤ x 0) (hin : ∀ q, 1 ≤ q → q < j → 2 + D (sgx x true 0 j) (q - 1) N ≤ x q)
    (hk : 1 + D (sgx x true 0 j) (j - 1) N ≤ x j)
    (hj : 2 ≤ X x j (sgx x true 0 j) N j)
    (hj3 : 1 ≤ j → X x j (sgx x true 0 j) N j % 2 = 1 → 3 ≤ X x j (sgx x true 0 j) N j)
    (hn : (if X x j (sgx x true 0 j) N j % 2 = 0 then 2 else 1) ≤ x (j + 1)) :
    Reach (cfg1 x j L) (cfg (clr (X x j (sgx x true 0 j) N) j) (j + 1) L) ∧
      sgx (clr (X x j (sgx x true 0 j) N) j) true 0 (j + 1) = 0 := by
  obtain ⟨hr, hodd⟩ := wrap_drains x j N (L := cons true (rep (x (j + 1)) [true, false] L)) hN h0 hin hk
  have hx1 : X x j (sgx x true 0 j) N (j + 1) = x (j + 1) := by
    simp only [X]; rw [if_neg (by omega), if_neg (by omega)]
  simp only [cfg1]
  generalize X x j (sgx x true 0 j) N = z at hr hodd hj hj3 hn hx1 ⊢
  rw [← hx1] at hr hn ⊢
  refine ⟨hr.trans (clear_trip z j L hodd hj hj3 hn), ?_⟩
  -- the counter is 0: block 0 even, blocks 1 .. j odd
  have hz0 : clr z j 0 % 2 = 0 := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; by_cases he : z 0 % 2 = 0 <;> simp [clr, he] <;> omega
    · obtain ⟨h1, _⟩ := hodd 0 h
      simp only [clr, if_neg (show ¬ (0 = j + 1) by omega), if_neg (show ¬ (0 = j ∧ z j % 2 = 0) by omega), if_true]
      omega
  have hall : ∀ i, i < j → clr z j (1 + i) % 2 = 1 := by
    intro i hi
    by_cases hij : 1 + i = j
    · subst hij
      by_cases he : z (1 + i) % 2 = 0 <;> simp [clr, he] <;> omega
    · rw [clr_other z j (1 + i) (by omega) hij (by omega)]
      exact (hodd (1 + i) (by omega)).1
  have hb : decide (clr z j 0 % 2 = 1) = false := by simp; omega
  simp only [sgx, hb]
  rw [show (false == true) = false from rfl, show false.toNat = 0 from rfl, sgx_zero (clr z j) j 1 hall]

end H59536

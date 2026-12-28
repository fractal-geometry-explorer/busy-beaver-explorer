/-!
# Leaving out a long stretch whose 0s lie in one class mod 3

A tape is a function `c : Nat → Bool`, cell 0 being the blank cell the head stands on when a round trip starts. `trf c Q` is the
tape after a round trip that turns at the pair `00` in cells `Q, Q+1` (`Trip.lean`), seen from the next blank cell, so every cell moves
up by one. `Tr c Q` says that the trip is an ordinary one with this turn.

`cut_run`: take a stretch `[a, e)` in which every 0 lies in one class mod 3, and leave out `len` cells (a multiple of 3) in
its middle. Then `B` round trips of the shorter tape are `B` round trips of the full tape: no trip turns inside the stretch, all cells
outside agree, and the cells near the cut follow the linear rule `it 3 n`, where `n` is the number of trips that
crossed it. `it_twice` makes `2^k` applications one exclusive-or with the tape shifted by `3 * 2^k`.
-/

namespace H696

/-- The tape up to the turn, followed by the virtual `1 1 0`. -/
def ext (c : Nat → Bool) (Q j : Nat) : Bool := if j ≤ Q then c j else decide (j ≤ Q + 2)

/-- The tape after a round trip with its turn at `Q`, seen from the next blank cell. -/
def trf (c : Nat → Bool) (Q : Nat) : Nat → Bool
  | 0 => false
  | i + 1 => if i ≤ Q then c i == ext c Q (i + 3) else if i = Q + 1 then true else c i

/-- The first `00` is at `Q, Q+1` and no 1 stands alone before it. -/
structure Tr (c : Nat → Bool) (Q : Nat) : Prop where
  h0 : c 0 = false
  q0 : c Q = false
  q1 : c (Q + 1) = false
  first : ∀ i, i < Q → c i = false → c (i + 1) = true
  lone : ∀ i, i + 2 ≤ Q → c i = false → c (i + 2) = false → c (i + 1) = false

/-- `B` round trips. The log holds, for each trip, its turn plus the number `r` of trips still to come in the caller's count. -/
inductive Run : Nat → Nat → (Nat → Bool) → (Nat → Bool) → List Nat → Prop
  | nil (r c) : Run 0 r c c []
  | cons {B r c Q c' l} : Tr c Q → Run B r (trf c Q) c' l → Run (B + 1) (r + 1) c c' ((Q + (r + 1)) :: l)

theorem Run.append {B1 B2 r : Nat} {c c1 c2 : Nat → Bool} {l1 l2 : List Nat} (h1 : Run B1 (B1 + r) c c1 l1)
    (h2 : Run B2 r c1 c2 l2) : Run (B1 + B2) (B1 + r) c c2 (l1 ++ l2) := by
  generalize hs : B1 + r = s at h1
  induction h1 generalizing r with
  | nil s c => have e : r = s := by omega
               subst e; simpa using h2
  | @cons B s c Q c' l ht hr ih =>
    have := ih (r := r) h2 (by omega)
    have e : B + 1 + B2 = B + B2 + 1 := by omega
    rw [e]
    exact Run.cons ht this

/-- `n` times the linear rule with shift `s`. -/
def it (s : Nat) : Nat → (Nat → Bool) → Nat → Bool
  | 0, c => c
  | n + 1, c => fun i => it s n c i == it s n c (i + s)

theorem it_comm (s n : Nat) (c : Nat → Bool) : it s n (fun i => c i == c (i + s)) = it s (n + 1) c := by
  induction n with
  | zero => rfl
  | succ n ih => funext i; show (it s n _ i == it s n _ (i + s)) = _; rw [ih]; rfl

theorem it_twice (s n : Nat) (c : Nat → Bool) : it s (2 * n) c = it (2 * s) n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    show ((it s (2 * n) c i == it s (2 * n) c (i + s)) == (it s (2 * n) c (i + s) == it s (2 * n) c (i + s + s))) = 
      (it (2 * s) n c i == it (2 * s) n c (i + 2 * s))
    rw [ih, show i + 2 * s = i + s + s by omega]
    cases it (2 * s) n c i <;> cases it (2 * s) n c (i + s) <;> cases it (2 * s) n c (i + s + s) <;> rfl

theorem it_congr {s w : Nat} {f g : Nat → Bool} (h : ∀ i, i < w → f i = g i) (n : Nat) :
    ∀ i, i + s * n < w → it s n f i = it s n g i := by
  induction n with
  | zero => intro i hi; exact h i hi
  | succ n ih =>
    intro i hi
    rw [Nat.mul_succ] at hi
    show (it s n f i == it s n f (i + s)) = (it s n g i == it s n g (i + s))
    rw [ih i (by omega), ih (i + s) (by omega)]

/-- What ties the full tape `x` to the shorter one `y` after `j` trips, `n` of them across the cut at `p`. -/
structure Tie (c : Nat → Bool) (a e p len t j n : Nat) (x y : Nat → Bool) : Prop where
  low : ∀ k, k + 3 * n < p + j → x k = y k
  high : ∀ k, p + j ≤ k → y k = x (k + len)
  zx : ∀ i, a ≤ i → i + 3 * n < e → x (i + j) = false → i % 3 = t
  zy : ∀ i, a ≤ i → i + 3 * n + len < e → y (i + j) = false → i % 3 = t
  mid : ∀ i, a < i → i + 3 * n < e → x (i + j) = it 3 n c i

variable {c : Nat → Bool} {a e p len t B : Nat}

theorem tie_low (h3 : a + 3 * B + 3 ≤ p) (he : p + len + 3 * B + 3 ≤ e) {j n Q : Nat} {x y : Nat → Bool} (hn : n ≤ j) (hj : j < B)
    (T : Tie c a e p len t j n x y) (h : Tr y Q) (hQ : Q < p + j) :
    Tr x Q ∧ Tie c a e p len t (j + 1) n (trf x Q) (trf y Q) := by
  have hQa : Q < a + j := by
    apply Classical.byContradiction; intro hc
    have h1 := T.zy (Q - j) (by omega) (by omega) (by rw [show Q - j + j = Q by omega]; exact h.q0)
    have h2 := T.zy (Q + 1 - j) (by omega) (by omega) (by rw [show Q + 1 - j + j = Q + 1 by omega]; exact h.q1)
    omega
  have ag : ∀ k, k ≤ Q + 2 → x k = y k := fun k hk => T.low k (by omega)
  refine ⟨⟨by rw [ag _ (by omega)]; exact h.h0, by rw [ag _ (by omega)]; exact h.q0, by rw [ag _ (by omega)]; exact h.q1, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro i hi; rw [ag i (by omega), ag (i + 1) (by omega)]; exact h.first i hi
  · intro i hi; rw [ag i (by omega), ag (i + 1) (by omega), ag (i + 2) (by omega)]; exact h.lone i hi
  · intro k hk
    match k with
    | 0 => rfl
    | i + 1 =>
      simp only [trf, ext]
      by_cases h1 : i ≤ Q
      · rw [ite_eq_left h1, ite_eq_left h1, ag i (by omega)]
        by_cases h2 : i + 3 ≤ Q
        · rw [ite_eq_left h2, ite_eq_left h2, ag (i + 3) (by omega)]
        · rw [ite_eq_right h2, ite_eq_right h2]
      · rw [ite_eq_right h1, ite_eq_right h1]
        by_cases h2 : i = Q + 1
        · rw [ite_eq_left h2, ite_eq_left h2]
        · rw [ite_eq_right h2, ite_eq_right h2]; exact T.low i (by omega)
  · intro k hk
    match k with
    | 0 => omega
    | i + 1 =>
      rw [show i + 1 + len = i + len + 1 by omega]
      simp only [trf]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      exact T.high i (by omega)
  · intro i ha hi hx
    rw [show i + (j + 1) = i + j + 1 by omega] at hx
    simp only [trf] at hx
    rw [ite_eq_right (by omega)] at hx
    split at hx
    · cases hx
    · exact T.zx i ha hi hx
  · intro i ha hi hx
    rw [show i + (j + 1) = i + j + 1 by omega] at hx
    simp only [trf] at hx
    rw [ite_eq_right (by omega)] at hx
    split at hx
    · cases hx
    · exact T.zy i ha hi hx
  · intro i ha hi
    rw [show i + (j + 1) = i + j + 1 by omega]
    simp only [trf]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact T.mid i ha hi

theorem tie_high (h3 : a + 3 * B + 3 ≤ p) (he : p + len + 3 * B + 3 ≤ e) {j n Q : Nat} {x y : Nat → Bool} (hn : n ≤ j) (hj : j < B)
    (T : Tie c a e p len t j n x y) (h : Tr y Q) (hQ : p + j ≤ Q) :
    Tr x (Q + len) ∧ Tie c a e p len t (j + 1) (n + 1) (trf x (Q + len)) (trf y Q) := by
  have hQe : e + j ≤ Q + 1 + 3 * n + len := by
    apply Classical.byContradiction; intro hc
    have h1 := T.zy (Q - j) (by omega) (by omega) (by rw [show Q - j + j = Q by omega]; exact h.q0)
    have h2 := T.zy (Q + 1 - j) (by omega) (by omega) (by rw [show Q + 1 - j + j = Q + 1 by omega]; exact h.q1)
    omega
  have zx' : ∀ k, a + j ≤ k → k + 3 * n < e + j → x k = false → (k - j) % 3 = t := by
    intro k h1 h2 h3; exact T.zx (k - j) (by omega) (by omega) (by rw [show k - j + j = k by omega]; exact h3)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [T.low 0 (by omega)]; exact h.h0
  · rw [← T.high Q hQ]; exact h.q0
  · rw [show Q + len + 1 = Q + 1 + len by omega, ← T.high (Q + 1) (by omega)]; exact h.q1
  · intro i hi h1
    by_cases hc1 : i + 1 + 3 * n < p + j
    · rw [T.low i (by omega)] at h1; rw [T.low (i + 1) hc1]; exact h.first i (by omega) h1
    · by_cases hc2 : p + j + len ≤ i
      · have := h.first (i - len) (by omega)
        rw [T.high _ (by omega), T.high _ (by omega), show i - len + len = i by omega,
          show i - len + 1 + len = i + 1 by omega] at this
        exact this h1
      · cases h2 : x (i + 1) with
        | true => rfl
        | false =>
          have a1 := zx' i (by omega) (by omega) h1
          have a2 := zx' (i + 1) (by omega) (by omega) h2
          omega
  · intro i hi h1 h2
    by_cases hc1 : i + 2 + 3 * n < p + j
    · rw [T.low i (by omega)] at h1; rw [T.low (i + 2) hc1] at h2; rw [T.low (i + 1) (by omega)]; exact h.lone i (by omega) h1 h2
    · by_cases hc2 : p + j + len ≤ i
      · have := h.lone (i - len) (by omega)
        rw [T.high _ (by omega), T.high _ (by omega), T.high _ (by omega), show i - len + len = i by omega,
          show i - len + 1 + len = i + 1 by omega, show i - len + 2 + len = i + 2 by omega] at this
        exact this h1 h2
      · have a1 := zx' i (by omega) (by omega) h1
        have a2 := zx' (i + 2) (by omega) (by omega) h2
        omega
  · intro k hk
    match k with
    | 0 => rfl
    | i + 1 =>
      simp only [trf, ext]
      rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), T.low i (by omega), T.low (i + 3) (by omega)]
  · intro k hk
    match k with
    | 0 => omega
    | i + 1 =>
      rw [show i + 1 + len = i + len + 1 by omega]
      simp only [trf, ext]
      by_cases h1 : i ≤ Q
      · rw [ite_eq_left h1, ite_eq_left (show i + len ≤ Q + len by omega), T.high i (by omega)]
        by_cases h2 : i + 3 ≤ Q
        · rw [ite_eq_left h2, ite_eq_left (show i + len + 3 ≤ Q + len by omega), T.high (i + 3) (by omega), show i + 3 + len = i + len + 3 by omega]
        · rw [ite_eq_right h2, ite_eq_right (show ¬ i + len + 3 ≤ Q + len by omega)]
          have : (i + 3 ≤ Q + 2) ↔ (i + len + 3 ≤ Q + len + 2) := by omega
          simp only [this]
      · rw [ite_eq_right h1, ite_eq_right (show ¬ i + len ≤ Q + len by omega)]
        by_cases h2 : i = Q + 1
        · rw [ite_eq_left h2, ite_eq_left (show i + len = Q + len + 1 by omega)]
        · rw [ite_eq_right h2, ite_eq_right (show ¬ i + len = Q + len + 1 by omega)]; exact T.high i (by omega)
  · intro i ha hi hx
    rw [show i + (j + 1) = i + j + 1 by omega] at hx
    simp only [trf, ext] at hx
    rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hx
    cases h1 : x (i + j) with
    | false => exact T.zx i ha (by omega) h1
    | true =>
      have := T.zx (i + 3) (by omega) (by omega) (by rw [show i + 3 + j = i + j + 3 by omega]; simpa [h1] using hx)
      omega
  · intro i ha hi hx
    rw [show i + (j + 1) = i + j + 1 by omega] at hx
    simp only [trf, ext] at hx
    rw [ite_eq_left (by omega), ite_eq_left (by omega)] at hx
    cases h1 : y (i + j) with
    | false => exact T.zy i ha (by omega) h1
    | true =>
      have := T.zy (i + 3) (by omega) (by omega) (by rw [show i + 3 + j = i + j + 3 by omega]; simpa [h1] using hx)
      omega
  · intro i ha hi
    rw [show i + (j + 1) = i + j + 1 by omega]
    simp only [trf, ext, it]
    rw [ite_eq_left (by omega), ite_eq_left (by omega), T.mid i ha (by omega), show i + j + 3 = i + 3 + j by omega, T.mid (i + 3) (by omega) (by omega)]

theorem tie_run (h3 : a + 3 * B + 3 ≤ p) (he : p + len + 3 * B + 3 ≤ e) {m r : Nat} {y y' : Nat → Bool} {l : List Nat}
    (h : Run m r y y' l) : ∀ {j n : Nat} {x : Nat → Bool}, n ≤ j → j + m ≤ B → Tie c a e p len t j n x y →
      ∃ x', Run m r x x' (l.map fun q => if q < p + (j + r) then q else q + len) ∧
        Tie c a e p len t (j + m) (n + l.countP fun q => !decide (q < p + (j + r))) x' y' ∧
        n + (l.countP fun q => !decide (q < p + (j + r))) ≤ j + m := by
  induction h with
  | nil r y => intro j n x hn hj T; exact ⟨x, Run.nil r x, T, by simpa using hn⟩
  | @cons m r y Q y' l ht hr ih =>
    intro j n x hn hj T
    have e1 : p + (j + (r + 1)) = p + (j + 1 + r) := by omega
    by_cases hQ : Q < p + j
    · obtain ⟨t1, t2⟩ := tie_low h3 he hn (by omega) T ht hQ
      obtain ⟨x', r1, r2, r3⟩ := ih (j := j + 1) (n := n) (by omega) (by omega) t2
      have hd : Q + (r + 1) < p + (j + 1 + r) := by omega
      refine ⟨x', ?_, ?_, ?_⟩
      · rw [e1, List.map_cons, ite_eq_left hd]; exact Run.cons t1 r1
      · rw [e1, List.countP_cons_of_neg (by simpa using hd), show j + (m + 1) = j + 1 + m by omega]; exact r2
      · rw [e1, List.countP_cons_of_neg (by simpa using hd)]; omega
    · obtain ⟨t1, t2⟩ := tie_high h3 he hn (by omega) T ht (by omega)
      obtain ⟨x', r1, r2, r3⟩ := ih (j := j + 1) (n := n + 1) (by omega) (by omega) t2
      have hd : ¬ Q + (r + 1) < p + (j + 1 + r) := by omega
      refine ⟨x', ?_, ?_, ?_⟩
      · rw [e1, List.map_cons, ite_eq_right hd, show Q + (r + 1) + len = Q + len + (r + 1) by omega]; exact Run.cons t1 r1
      · rw [e1, List.countP_cons_of_pos (by simpa using Nat.le_of_not_lt hd), show j + (m + 1) = j + 1 + m by omega,
          show ∀ u, n + (u + 1) = n + 1 + u by intro u; omega]; exact r2
      · rw [e1, List.countP_cons_of_pos (by simpa using Nat.le_of_not_lt hd)]; omega

/-- **A stretch with its 0s in one class can be shortened.** `y` is `x` without the `len` cells from `p` on. -/
theorem cut_run (h3 : a + 3 * B + 3 ≤ p) (he : p + len + 3 * B + 3 ≤ e) (hlen : len % 3 = 0) {r : Nat} {x y y' : Nat → Bool} {l : List Nat}
    (hx : ∀ i, a ≤ i → i < e → x i = false → i % 3 = t) (hlow : ∀ k, k < p → y k = x k) (hhigh : ∀ k, p ≤ k → y k = x (k + len))
    (h : Run B r y y' l) : ∃ x' n, n = (l.countP fun q => !decide (q < p + r)) ∧ n ≤ B ∧
      Run B r x x' (l.map fun q => if q < p + r then q else q + len) ∧
      (∀ k, k + 3 * n < p + B → x' k = y' k) ∧ (∀ k, p + B ≤ k → x' (k + len) = y' k) ∧
      (∀ i, a < i → i + 3 * n < e → x' (i + B) = it 3 n x i) := by
  have T : Tie x a e p len t 0 0 x y := by
    refine ⟨fun k hk => (hlow k (by omega)).symm, fun k hk => hhigh k (by omega), fun i h1 h2 => hx i h1 (by omega), ?_, fun i _ _ => rfl⟩
    intro i h1 h2 h4
    by_cases hp : i < p
    · exact hx i h1 (by omega) (by rw [← hlow i hp]; exact h4)
    · have := hx (i + len) (by omega) (by omega) (by rw [← hhigh i (by omega)]; exact h4)
      omega
  obtain ⟨x', r1, r2, r3⟩ := tie_run h3 he h (j := 0) (n := 0) (x := x) (Nat.le_refl 0) (by omega) T
  simp only [Nat.zero_add] at r1 r2 r3
  exact ⟨x', _, rfl, r3, r1, r2.low, fun k hk => (r2.high k hk).symm, r2.mid⟩

end H696

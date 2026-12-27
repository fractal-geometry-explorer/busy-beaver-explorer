/-!
# A subtract-and-triple map meets its halting line in every residue class of the start

The rounds of this machine act on two counts by `S (u, v) = (3u + 2, v - u - 1)` when `u < v` and
`B (u, v) = (3v + 3, u - v - 2)` when `u ≥ v + 2` (one more, or two more, in the other family), and the machine halts
when `u - v` is 0 or 1.  This file is about that map only, on the integers.

`exists_halting`: if a scheme `X` passes the finite check `Good X`, then for **every** modulus `m ≥ 1` there are
counts `u ≡ u0`, `v ≡ v0 (mod m)` whose orbit, with every order test met, ends on the halting line.  Three parts.

* `lift` (I): for a word `w` of moves, the final difference is `α u + β v + γ` with `α, β` coprime (`Lin`), so a start
  whose final difference is right modulo `m` can be corrected by multiples of `m` until it is right exactly; and
  there is a positive direction in which the difference does not change (`Dir`), along which all order tests are met
  in the end, because each order test says no more than that the next pair is positive.
* `power` (II): there is an `A` with `M ∣ A` such that `T = 3^(A - G)` satisfies `3^G T² ≡ T (mod M)` (pigeonhole).
* `chk` (III): a scheme is a list of moves `B` and blocks `S^(A + c)`, `c ≥ -G` small.  Modulo `M` every count along
  it is `(p + r T) / 2^i` with fixed integers `p, r`, whatever `M` is; `chk` computes them, and the end is on the
  halting line if `r` cancels.  So one finite computation serves all moduli.
-/

namespace SubTriple

/-! ## The map, without its order tests -/

/-- 0 or 1, by family. -/
def e (J : Bool) : Int := if J then 1 else 0

/-- One move: `true` is `S`, `false` is `B`. -/
def mv (s J : Bool) (u v : Int) : Bool × Int × Int :=
  if s then (J, 3 * u + 2 + e J, v - u - 1) else (!J, 3 * v + 3 + 2 * e J, u - v - 2)

/-- The difference of the counts after a word of moves. -/
def dif : List Bool → Bool → Int → Int → Int
  | [], _, u, v => u - v
  | s :: w, J, u, v => dif w (mv s J u v).1 (mv s J u v).2.1 (mv s J u v).2.2

/-- An orbit that ends on the halting line, with all order tests met and all counts at least 3. -/
inductive Halting : Bool → Int → Int → Prop
  | stop {J u v} : 3 ≤ u → 3 ≤ v → (u = v ∨ u = v + 1) → Halting J u v
  | s {J u v} : 3 ≤ u → 3 ≤ v → u < v → Halting J (3 * u + 2 + e J) (v - u - 1) → Halting J u v
  | b {J u v} : 3 ≤ u → 3 ≤ v → v + 2 ≤ u → Halting (!J) (3 * v + 3 + 2 * e J) (u - v - 2) → Halting J u v

theorem Halting.ge {J : Bool} {u v : Int} (h : Halting J u v) : 3 ≤ u ∧ 3 ≤ v := by
  cases h <;> exact ⟨by assumption, by assumption⟩

/-! ## I. From a residue to a real orbit -/

/-- The final difference is linear in the start, with coprime coefficients. -/
def Lin (w : List Bool) (J : Bool) : Prop :=
  ∃ α β x y : Int, (∀ u v h k, dif w J (u + h) (v + k) = dif w J u v + (α * h + β * k)) ∧
    α * x + β * y = 1 ∧ β % 3 ≠ 0 ∧ (α + β) % 3 = 0

theorem lin : ∀ (w : List Bool) (J : Bool), Lin w J
  | [], J => ⟨1, -1, 1, 0, by intro u v h k; simp only [dif]; omega, by omega, by omega, by omega⟩
  | true :: w, J => by
    obtain ⟨α, β, x, y, h1, h2, h3, h4⟩ := lin w J
    have hl : ∀ u v h k, dif (true :: w) J (u + h) (v + k) =
        dif (true :: w) J u v + ((3 * α - β) * h + β * k) := by
      intro u v h k
      have := h1 (3 * u + 2 + e J) (v - u - 1) (3 * h) (k - h)
      simp only [dif, mv, ite_true]
      rw [show 3 * (u + h) + 2 + e J = 3 * u + 2 + e J + 3 * h by omega,
        show v + k - (u + h) - 1 = v - u - 1 + (k - h) by omega, this]
      grind
    have h5 : (3 * α - β) * x + β * (3 * y + x) = 3 := by grind
    rcases (by omega : β % 3 = 1 ∨ β % 3 = 2) with hb | hb
    · refine ⟨3 * α - β, β, -(β / 3) * x, 1 - (β / 3) * (3 * y + x), hl, ?_, h3, by omega⟩
      have : β = 3 * (β / 3) + 1 := by omega
      grind
    · refine ⟨3 * α - β, β, (β / 3 + 1) * x, (β / 3 + 1) * (3 * y + x) - 1, hl, ?_, h3, by omega⟩
      have : β = 3 * (β / 3) + 2 := by omega
      grind
  | false :: w, J => by
    obtain ⟨α, β, x, y, h1, h2, h3, h4⟩ := lin w (!J)
    have hl : ∀ u v h k, dif (false :: w) J (u + h) (v + k) =
        dif (false :: w) J u v + (β * h + (3 * α - β) * k) := by
      intro u v h k
      have := h1 (3 * v + 3 + 2 * e J) (u - v - 2) (3 * k) (h - k)
      simp only [dif, mv]
      rw [show 3 * (v + k) + 3 + 2 * e J = 3 * v + 3 + 2 * e J + 3 * k by omega,
        show u + h - (v + k) - 2 = u - v - 2 + (h - k) by omega]
      simp only [Bool.false_eq_true, ite_false]
      rw [this]
      grind
    have h5 : β * (3 * y + x) + (3 * α - β) * x = 3 := by grind
    rcases (by omega : β % 3 = 1 ∨ β % 3 = 2) with hb | hb
    · refine ⟨β, 3 * α - β, 1 - (β / 3) * (3 * y + x), -(β / 3) * x, hl, ?_, by omega, by omega⟩
      have : β = 3 * (β / 3) + 1 := by omega
      grind
    · refine ⟨β, 3 * α - β, (β / 3 + 1) * (3 * y + x) - 1, (β / 3 + 1) * x, hl, ?_, by omega, by omega⟩
      have : β = 3 * (β / 3) + 2 := by omega
      grind

/-- A positive direction along which a start with the right final difference becomes a real halting orbit. -/
theorem dir : ∀ (w : List Bool) (J : Bool), ∃ p q : Int, 0 < p ∧ 0 < q ∧
    ∀ u v, (dif w J u v = 0 ∨ dif w J u v = 1) → ∃ N0 : Int, 0 ≤ N0 ∧ ∀ N, N0 ≤ N → Halting J (u + N * p) (v + N * q)
  | [], J => ⟨1, 1, by omega, by omega, fun u v h => ⟨u.natAbs + v.natAbs + 3, by omega, fun N hN => by
      simp only [dif] at h
      exact .stop (by omega) (by omega) (by omega)⟩⟩
  | true :: w, J => by
    obtain ⟨p, q, hp, hq, hw⟩ := dir w J
    refine ⟨p, 3 * q + p, hp, by omega, fun u v h => ?_⟩
    simp only [dif, mv, ite_true] at h
    obtain ⟨N0, h0, hN⟩ := hw _ _ h
    refine ⟨N0 + (u.natAbs + v.natAbs + 3), by omega, fun N hh => ?_⟩
    have h1 := hN (3 * N) (by omega)
    have hg := h1.ge
    have hNp : N ≤ N * p := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ N by omega); omega
    have hNq : N ≤ N * q := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ N by omega); omega
    have e1 : N * (3 * q + p) = 3 * (N * q) + N * p := by grind
    have e2 : 3 * N * p = 3 * (N * p) := by grind
    have e3 : 3 * N * q = 3 * (N * q) := by grind
    rw [e2, e3] at h1 hg
    rw [e1]
    refine .s (by omega) (by omega) (by omega) ?_
    rw [show 3 * (u + N * p) + 2 + e J = 3 * u + 2 + e J + 3 * (N * p) by omega,
      show v + (3 * (N * q) + N * p) - (u + N * p) - 1 = v - u - 1 + 3 * (N * q) by omega]
    exact h1
  | false :: w, J => by
    obtain ⟨p, q, hp, hq, hw⟩ := dir w (!J)
    refine ⟨3 * q + p, p, by omega, hp, fun u v h => ?_⟩
    simp only [dif, mv, Bool.false_eq_true, ite_false] at h
    obtain ⟨N0, h0, hN⟩ := hw _ _ h
    refine ⟨N0 + (u.natAbs + v.natAbs + 3), by omega, fun N hh => ?_⟩
    have h1 := hN (3 * N) (by omega)
    have hg := h1.ge
    have hNp : N ≤ N * p := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ p by omega) (show 0 ≤ N by omega); omega
    have hNq : N ≤ N * q := by have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ q by omega) (show 0 ≤ N by omega); omega
    have e1 : N * (3 * q + p) = 3 * (N * q) + N * p := by grind
    have e2 : 3 * N * p = 3 * (N * p) := by grind
    have e3 : 3 * N * q = 3 * (N * q) := by grind
    rw [e2, e3] at h1 hg
    rw [e1]
    refine .b (by omega) (by omega) (by omega) ?_
    rw [show 3 * (v + N * p) + 3 + 2 * e J = 3 * v + 3 + 2 * e J + 3 * (N * p) by omega,
      show u + (3 * (N * q) + N * p) - (v + N * p) - 2 = u - v - 2 + 3 * (N * q) by omega]
    exact h1

/-- **Part I.**  A word whose final difference is 0 or 1 modulo `m` gives a real halting orbit from a start with the
same remainders modulo `m`. -/
theorem lift {w : List Bool} {J : Bool} {u v m t c : Int} (hm : 0 < m) (ht : t = 0 ∨ t = 1)
    (h : dif w J u v = t + m * c) : ∃ a b, Halting J (u + m * a) (v + m * b) := by
  obtain ⟨α, β, x, y, h1, h2, _, _⟩ := lin w J
  obtain ⟨p, q, _, _, hd⟩ := dir w J
  have h3 := h1 u v (m * (-c * x)) (m * (-c * y))
  have h4 : α * (m * (-c * x)) + β * (m * (-c * y)) = -(m * c) := by
    have : α * (m * (-c * x)) + β * (m * (-c * y)) = -(m * c) * (α * x + β * y) := by grind
    rw [this, h2]; omega
  obtain ⟨N0, h0, hN⟩ := hd _ _ (show dif w J (u + m * (-c * x)) (v + m * (-c * y)) = 0 ∨ _ = 1 by omega)
  have h5 := hN (m * N0) (by have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ m by omega) h0; omega)
  refine ⟨-c * x + N0 * p, -c * y + N0 * q, ?_⟩
  rw [show u + m * (-c * x + N0 * p) = u + m * (-c * x) + m * N0 * p by grind,
    show v + m * (-c * y + N0 * q) = v + m * (-c * y) + m * N0 * q by grind]
  exact h5

/-! ## II. A power of 3 that is almost idempotent -/

theorem pigeon : ∀ (m : Nat) (f : Nat → Nat), (∀ i, i ≤ m → f i < m) → ∃ i j, i < j ∧ j ≤ m ∧ f i = f j := by
  intro m
  induction m with
  | zero => intro f h; exact absurd (h 0 (Nat.le_refl 0)) (by omega)
  | succ m ih =>
    intro f h
    by_cases hx : ∃ i, i ≤ m ∧ f i = f (m + 1)
    · obtain ⟨i, hi, he⟩ := hx
      exact ⟨i, m + 1, by omega, Nat.le_refl _, he⟩
    · obtain ⟨i, j, hij, hj, he⟩ := ih (fun i => if f i < f (m + 1) then f i else f i - 1) (fun i hi => by
        have h1 := h i (by omega)
        have h2 := h (m + 1) (Nat.le_refl _)
        have h3 : f i ≠ f (m + 1) := fun e => hx ⟨i, hi, e⟩
        split <;> omega)
      have h1 : f i ≠ f (m + 1) := fun e => hx ⟨i, by omega, e⟩
      have h2 : f j ≠ f (m + 1) := fun e => hx ⟨j, by omega, e⟩
      refine ⟨i, j, hij, by omega, ?_⟩
      split at he <;> split at he <;> omega

/-- For every modulus there are `A`, a multiple of it, and `T = 3^(A - G)` with `3^G T² ≡ T`. -/
theorem power (G M : Nat) (hM : 0 < M) : ∃ A a : Nat, A = M * a ∧ G ≤ A ∧
    ∃ k : Int, (3 : Int) ^ G * ((3 : Int) ^ (A - G) * (3 : Int) ^ (A - G)) = (3 : Int) ^ (A - G) + M * k := by
  obtain ⟨i, j, hij, _, he⟩ := pigeon M (fun i => 3 ^ i % M) (fun i _ => Nat.mod_lt _ hM)
  have h1 : ∃ k : Int, (3 : Int) ^ (i + (j - i)) = (3 : Int) ^ i + M * k := by
    refine ⟨(3 ^ j / M : Nat) - (3 ^ i / M : Nat), ?_⟩
    have a1 := Nat.div_add_mod (3 ^ j) M
    have a2 := Nat.div_add_mod (3 ^ i) M
    rw [show i + (j - i) = j by omega]
    have b1 : ((3 ^ j : Nat) : Int) = (3 : Int) ^ j := by simp
    have b2 : ((3 ^ i : Nat) : Int) = (3 : Int) ^ i := by simp
    rw [← b1, ← b2, Int.mul_sub, ← Int.natCast_mul, ← Int.natCast_mul]
    omega
  have h2 : ∀ n, ∃ k : Int, (3 : Int) ^ (i + (j - i) * n) = (3 : Int) ^ i + M * k := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨k1, hk1⟩ := h1
      refine ⟨k1 + k * (3 : Int) ^ (j - i), ?_⟩
      rw [show i + (j - i) * (n + 1) = i + (j - i) * n + (j - i) by rw [Nat.mul_succ]; omega, Int.pow_add, hk]
      rw [Int.pow_add] at hk1
      grind
  have hp : 0 < j - i := by omega
  have hge : i + G ≤ M * ((j - i) * (i + G)) := by
    have := Nat.mul_le_mul hM (Nat.mul_le_mul hp (Nat.le_refl (i + G)))
    simpa using this
  refine ⟨M * ((j - i) * (i + G)), (j - i) * (i + G), rfl, by omega, ?_⟩
  obtain ⟨k, hk⟩ := h2 (M * (i + G))
  generalize hA : M * ((j - i) * (i + G)) = A at *
  have hA' : (j - i) * (M * (i + G)) = A := by rw [← hA]; exact Nat.mul_left_comm _ _ _
  rw [hA'] at hk
  refine ⟨k * (3 : Int) ^ (A - G - i), ?_⟩
  have e1 : (3 : Int) ^ G * ((3 : Int) ^ (A - G) * (3 : Int) ^ (A - G)) = (3 : Int) ^ (i + A) * (3 : Int) ^ (A - G - i) := by
    rw [← Int.pow_add, ← Int.pow_add, ← Int.pow_add]; congr 1; omega
  have e2 : (3 : Int) ^ (A - G) = (3 : Int) ^ i * (3 : Int) ^ (A - G - i) := by
    rw [← Int.pow_add]; congr 1; omega
  rw [e1, hk, e2]
  grind

/-! ## III. One finite check for all moduli -/

/-- A piece of a scheme: the move `B`, or the block `S^(A - G + j)`. -/
inductive Piece where
  | b
  | x (j : Nat)

/-- The word of a scheme, for given `A - G`. -/
def word (n : Nat) : List Piece → List Bool
  | [] => []
  | .b :: l => false :: word n l
  | .x j :: l => List.replicate (n + j) true ++ word n l

/-- What a block of `S` does. -/
theorem block (J : Bool) : ∀ (n : Nat) (u v : Int), ∃ u' v' : Int,
    2 * u' + 2 + e J = (3 : Int) ^ n * (2 * u + 2 + e J) ∧ 2 * v' + u' = 2 * v + u + e J * n ∧
    ∀ w, dif (List.replicate n true ++ w) J u v = dif w J u' v'
  | 0, u, v => ⟨u, v, by simp, by simp, fun _ => rfl⟩
  | n + 1, u, v => by
    obtain ⟨u', v', h1, h2, h3⟩ := block J n (3 * u + 2 + e J) (v - u - 1)
    refine ⟨u', v', ?_, ?_, fun w => ?_⟩
    · rw [h1, Int.pow_succ]; grind
    · rw [h2]; push_cast; grind
    · rw [List.replicate_succ, List.cons_append]; exact h3 w

/-- The counts along a scheme, as `D u ≡ p + r T`, `D v ≡ p' + r' T`; `some D` if the end is on the halting line. -/
def chk (G : Nat) : List Piece → Bool → (D p r p' r' : Int) → Option Int
  | [], _, D, p, r, p', r' => if r = r' ∧ (p = p' ∨ p = p' + D) then some D else none
  | .b :: l, J, D, p, r, p', r' => chk G l (!J) D (3 * p' + (3 + 2 * e J) * D) (3 * r') (p - p' - 2 * D) (r - r')
  | .x j :: l, J, D, p, r, p', r' =>
    let s := 3 ^ j * r / 3 ^ G
    let f := 3 ^ j * (2 * p + D * (2 + e J)) + 2 * s
    if 3 ^ j * r = 3 ^ G * s then
      chk G l J (4 * D) (-2 * D * (2 + e J)) (2 * f)
        (2 * (2 * p' + p) + 2 * D * e J * (j - G) + D * (2 + e J)) (2 * (2 * r' + r) - f)
    else none

theorem chk_ok {G A : Nat} {M a k T : Int} (hG : G ≤ A) (hA : (A : Int) = M * a) (hT : T = (3 : Int) ^ (A - G))
    (hk : (3 : Int) ^ G * (T * T) = T + M * k) :
    ∀ (l : List Piece) (J : Bool) (D p r p' r' De u v z z' : Int), chk G l J D p r p' r' = some De →
      D * u = p + r * T + M * z → D * v = p' + r' * T + M * z' →
      ∃ t y : Int, (t = 0 ∨ t = 1) ∧ De * dif (word (A - G) l) J u v = De * t + M * y
  | [], J, D, p, r, p', r', De, u, v, z, z', h, hu, hv => by
    simp only [chk] at h
    split at h
    · rename_i hc
      cases h
      obtain ⟨rfl, rfl | rfl⟩ := hc
      · exact ⟨0, z - z', .inl rfl, by simp only [word, dif]; grind⟩
      · exact ⟨1, z - z', .inr rfl, by simp only [word, dif]; grind⟩
    · cases h
  | .b :: l, J, D, p, r, p', r', De, u, v, z, z', h, hu, hv => by
    simp only [chk] at h
    obtain ⟨t, y, ht, hy⟩ := chk_ok hG hA hT hk l (!J) _ _ _ _ _ De (3 * v + 3 + 2 * e J) (u - v - 2)
      (3 * z') (z - z') h (by grind) (by grind)
    exact ⟨t, y, ht, by simpa only [word, dif, mv, Bool.false_eq_true, ite_false] using hy⟩
  | .x j :: l, J, D, p, r, p', r', De, u, v, z, z', h, hu, hv => by
    simp only [chk] at h
    split at h
    · rename_i hs
      have ih := fun u' v' y y' => chk_ok hG hA hT hk l J _ _ _ _ _ De u' v' y y' h
      clear h
      generalize 3 ^ j * r / 3 ^ G = s at ih hs
      obtain ⟨u', v', h1, h2, h3⟩ := block J (A - G + j) u v
      rw [Int.pow_add, ← hT] at h1
      have hn : ((A - G + j : Nat) : Int) = M * a + (j - G) := by omega
      rw [hn] at h2
      generalize (3 : Int) ^ j = P at *
      generalize (3 : Int) ^ G = Q at *
      have hu' : 4 * D * u' = -2 * D * (2 + e J) + 2 * (P * (2 * p + D * (2 + e J)) + 2 * s) * T +
          M * (4 * s * k + 4 * P * T * z) := by
        have a1 : 4 * D * u' = 2 * D * (T * P * (2 * u + 2 + e J)) - 2 * D * (2 + e J) := by rw [← h1]; grind
        have a2 : 2 * D * (T * P * (2 * u + 2 + e J)) = 2 * T * P * (2 * (D * u) + D * (2 + e J)) := by grind
        have a3 : P * r * (T * T) = s * (T + M * k) := by rw [hs, ← hk]; grind
        rw [a1, a2, hu]
        grind
      have hv' : 4 * D * v' = (2 * (2 * p' + p) + 2 * D * e J * (j - G) + D * (2 + e J)) +
          (2 * (2 * r' + r) - (P * (2 * p + D * (2 + e J)) + 2 * s)) * T +
          M * (4 * z' + 2 * z + 2 * D * e J * a - (2 * s * k + 2 * P * T * z)) := by
        have b1 : 4 * D * v' = 2 * (2 * (D * v) + D * u) + 2 * D * e J * (M * a + (j - G)) - 2 * D * u' := by
          have : 4 * D * v' + 2 * D * u' = 2 * D * (2 * v' + u') := by grind
          rw [h2] at this
          grind
        have b2 : 2 * (2 * D * u') = 2 * (-D * (2 + e J) + (P * (2 * p + D * (2 + e J)) + 2 * s) * T +
          M * (2 * s * k + 2 * P * T * z)) := by grind
        have b3 := Int.eq_of_mul_eq_mul_left (by omega : (2 : Int) ≠ 0) b2
        rw [b1, hu, hv, b3]
        grind
      obtain ⟨t, y, ht, hy⟩ := ih u' v' _ _ hu' hv'
      exact ⟨t, y, ht, by rw [word, h3]; exact hy⟩
    · cases h

/-- **Every modulus.**  If a scheme passes the check from `(u, v)`, then for every `m ≥ 1` there is a real halting
orbit from a pair with the same remainders modulo `m`. -/
theorem exists_halting {G : Nat} {l : List Piece} {J : Bool} {u v De : Int} (h : chk G l J 1 u 0 v 0 = some De)
    (hD : 0 < De) {m : Nat} (hm : 0 < m) : ∃ a b : Int, Halting J (u + m * a) (v + m * b) := by
  have hM : ((De.toNat * m : Nat) : Int) = De * m := by push_cast; rw [Int.toNat_of_nonneg (by omega)]
  obtain ⟨A, a, hA, hG, k, hk⟩ := power G (De.toNat * m) (Nat.mul_pos (by omega) hm)
  obtain ⟨t, y, ht, hy⟩ := chk_ok (M := De * m) (a := a) hG (by rw [hA, Int.natCast_mul, hM]) rfl
    (by rw [hk, hM]) l J 1 u 0 v 0 De u v 0 0 h (by omega) (by omega)
  have h1 : De * dif (word (A - G) l) J u v = De * (t + m * y) := by rw [hy]; grind
  exact lift (by omega) ht (Int.eq_of_mul_eq_mul_left (by omega) h1)

/-! ## The two starts -/

/-- For the start `(3, 0)` in the first family: `S^A B B S^A B S^(A-2) B S^(A-3) B S^(A-2)`. -/
def schemeP : List Piece := [.x 9, .b, .b, .x 9, .b, .x 7, .b, .x 6, .b, .x 7]

theorem every_modulus_30 {m : Nat} (hm : 0 < m) : ∃ a b : Int, Halting false (3 + m * a) (0 + m * b) :=
  exists_halting (G := 9) (l := schemeP) (De := 4 ^ 5) (by decide +kernel) (by decide) hm

/-- For the start `(1, 3)` in the first family. -/
def schemeR : List Piece := [.x 8, .b, .x 7, .b, .b, .b, .x 6, .b, .x 8, .b, .x 9]

theorem every_modulus_13 {m : Nat} (hm : 0 < m) : ∃ a b : Int, Halting false (1 + m * a) (3 + m * b) :=
  exists_halting (G := 9) (l := schemeR) (De := 4 ^ 5) (by decide +kernel) (by decide) hm

end SubTriple

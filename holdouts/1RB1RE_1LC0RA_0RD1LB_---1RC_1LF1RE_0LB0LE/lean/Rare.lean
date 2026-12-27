import Map
import TM.FairShare

/-!
# How few pairs `(p, r)` lead to a halt

The map `f` of `Map.lean` has two moves that go on, a doubling `(p, r) ↦ (2p + 2, r - p - 1)` and a reset
`(p, r) ↦ (p - r, 4r + 2)`, and two special pairs: `(p, p + 1)` halts and `(p, p)` starts again from `(2, 4p + 1)`.

Fix the moves that lead from a start to a special pair.  The starts with these moves lie on one line `b r = a p + c`, where `a` and `b` are
odd and have no common factor (`Line`).  So their sizes `p + r` are `a + b` apart: each choice of moves takes at most one start out of
`a + b` sizes in a row (`line_count`).  A doubling in front makes `(a, b)` into `(2a + b, b)`, a reset into
`(a, a + 4b)`, and the sum of `1 / (a + b)` over all choices of moves, of any length, is finite, below 4 (`pot_step`).

`count`: among all pairs `(p, r)` with `p + r` in `[N, N + M)`, for each kind of special pair at most `4 M + 2^k` meet it within `k`
steps, out of more than `N M` pairs.
-/

namespace H107208.Rare

open TM
open TM.FairShare (S S_congr S_congr' S_plus S_append S_const)

/-! ## Walks as sums over moves -/

/-- 1 at the special pairs `r = p + e`. -/
def hit (e p r : Nat) : Nat := if r = p + e then 1 else 0

/-- `g` after a doubling. -/
def dbl (g : Nat → Nat → Nat) (p r : Nat) : Nat := if p + 2 ≤ r then g (2 * p + 2) (r - p - 1) else 0

/-- `g` after a reset. -/
def rst (g : Nat → Nat → Nat) (p r : Nat) : Nat := if r < p then g (p - r) (4 * r + 2) else 0

/-- `g` summed over all sequences of fewer than `k` moves. -/
def T : Nat → (Nat → Nat → Nat) → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | k + 1, g, p, r => g p r + T k (dbl g) p r + T k (rst g) p r

/-- 1 if the walk meets a special pair `r = p + e` as its first special pair, within `k` steps. -/
def meets (e : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, p, r =>
    if r = p + e then 1 else if p + 2 ≤ r then meets e k (2 * p + 2) (r - p - 1)
    else if r < p then meets e k (p - r) (4 * r + 2) else 0

theorem dbl_add (g h : Nat → Nat → Nat) : dbl (fun p r => g p r + h p r) = fun p r => dbl g p r + dbl h p r := by
  funext p r; unfold dbl; split <;> rfl

theorem T_front : ∀ (k : Nat) (g : Nat → Nat → Nat) (p r : Nat), T (k + 1) g p r = g p r + dbl (T k g) p r + rst (T k g) p r
  | 0, g, p, r => by simp [T, dbl, rst]
  | k + 1, g, p, r => by
    rw [T, T_front k (dbl g), T_front k (rst g)]
    have D : ∀ G, dbl G p r = if p + 2 ≤ r then G (2 * p + 2) (r - p - 1) else 0 := fun _ => rfl
    have R : ∀ G, rst G p r = if r < p then G (p - r) (4 * r + 2) else 0 := fun _ => rfl
    rw [D (T (k + 1) g), D (T k (dbl g)), D (T k (rst g)), R (T (k + 1) g), R (T k (dbl g)), R (T k (rst g)), D g, R g]
    simp only [T]
    split <;> split <;> omega

theorem meets_le (e : Nat) (he : e ≤ 1) : ∀ k p r, meets e k p r ≤ T k (hit e) p r
  | 0, _, _ => Nat.le_refl _
  | k + 1, p, r => by
    rw [T_front, meets]
    by_cases h : r = p + e
    · rw [ite_eq_left h, hit, ite_eq_left h]; omega
    · rw [ite_eq_right h]
      by_cases h₁ : p + 2 ≤ r
      · rw [ite_eq_left h₁]
        have := meets_le e he k (2 * p + 2) (r - p - 1)
        unfold dbl; rw [ite_eq_left h₁]; omega
      · rw [ite_eq_right h₁]
        by_cases h₂ : r < p
        · rw [ite_eq_left h₂]
          have := meets_le e he k (p - r) (4 * r + 2)
          unfold rst; rw [ite_eq_left h₂]; omega
        · rw [ite_eq_right h₂]; exact Nat.zero_le _

/-! ## Each sequence of moves is a line -/

/-- `g` counts some points of one line `b r = a p + c`. -/
structure Line (a b : Nat) (g : Nat → Nat → Nat) : Prop where
  ha : a % 2 = 1
  hb : b % 2 = 1
  co : Nat.Coprime a b
  le : ∀ p r, g p r ≤ 1
  on : ∃ c : Int, ∀ p r, 0 < g p r → (b : Int) * r = a * p + c

theorem line_hit (e : Nat) : Line 1 1 (hit e) where
  ha := rfl
  hb := rfl
  co := by decide
  le p r := by unfold hit; split <;> omega
  on := ⟨e, fun p r h => by unfold hit at h; split at h <;> omega⟩

theorem line_dbl {a b : Nat} {g : Nat → Nat → Nat} (L : Line a b g) : Line (2 * a + b) b (dbl g) where
  ha := by have := L.hb; omega
  hb := L.hb
  co := by
    have h₂ : Nat.Coprime 2 b := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, L.hb]; rfl
    have := Nat.Coprime.mul_left h₂ L.co
    rw [Nat.coprime_iff_gcd_eq_one] at this ⊢
    simpa using this
  le p r := by unfold dbl; split; exact L.le _ _; omega
  on := by
    obtain ⟨c, h⟩ := L.on
    refine ⟨2 * a + b + c, fun p r hg => ?_⟩
    unfold dbl at hg
    split at hg
    · next hr =>
      have := h _ _ hg
      obtain ⟨u, rfl⟩ : ∃ u, r = p + 2 + u := ⟨r - (p + 2), by omega⟩
      rw [show p + 2 + u - p - 1 = u + 1 by omega] at this
      push_cast at this ⊢
      grind
    · omega

theorem line_rst {a b : Nat} {g : Nat → Nat → Nat} (L : Line a b g) : Line a (a + 4 * b) (rst g) where
  ha := L.ha
  hb := by have := L.ha; omega
  co := by
    have h₂ : Nat.Coprime 4 a := by
      have : Nat.Coprime 2 a := by rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec, L.ha]; rfl
      exact Nat.Coprime.mul_left this this
    have := (Nat.Coprime.mul_left h₂ L.co.symm).symm
    rw [Nat.coprime_iff_gcd_eq_one] at this ⊢
    simpa using this
  le p r := by unfold rst; split; exact L.le _ _; omega
  on := by
    obtain ⟨c, h⟩ := L.on
    refine ⟨c - 2 * b, fun p r hg => ?_⟩
    unfold rst at hg
    split at hg
    · next hr =>
      have := h _ _ hg
      obtain ⟨u, rfl⟩ : ∃ u, p = r + 1 + u := ⟨p - (r + 1), by omega⟩
      rw [show r + 1 + u - r = u + 1 by omega] at this
      push_cast at this ⊢
      grind
    · omega

/-! ## Counting a line -/

theorem S_pos_le {g : Nat → Nat} {n t : Nat} (h : t < n) : g t ≤ S n g := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [S]
    by_cases ht : t = n
    · subst ht; omega
    · have := ih (by omega); omega

/-- At most one term counts. -/
theorem S_le_one {g : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t ≤ 1) → (∀ s t, s < n → t < n → 0 < g s → 0 < g t → s = t) → S n g ≤ 1
  | 0, _, _ => by simp [S]
  | n + 1, h₁, h₂ => by
    rw [S]
    have := h₁ n (by omega)
    by_cases hn : g n = 0
    · have := S_le_one (n := n) (fun t ht => h₁ t (by omega)) (fun s t hs ht => h₂ s t (by omega) (by omega)); omega
    · have : S n g = 0 := by
        apply Classical.byContradiction; intro h
        obtain ⟨t, ht, hg⟩ := TM.FairShare.S_pos (Nat.pos_of_ne_zero h)
        have := h₂ t n (by omega) (by omega) hg (by omega); omega
      omega

/-- Terms that count are `q` apart. -/
theorem S_spaced (q : Nat) (hq : 0 < q) {g : Nat → Nat} (h₁ : ∀ t, g t ≤ 1)
    (h₂ : ∀ s t, 0 < g s → 0 < g t → s % q = t % q) (M : Nat) : S M g * q ≤ M + q := by
  induction M using Nat.strongRecOn with
  | _ M ih =>
  by_cases hM : M ≤ q
  · have : S M g ≤ 1 := S_le_one (fun t _ => h₁ t) fun s t hs ht gs gt => by
      have := h₂ s t gs gt
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    have := Nat.mul_le_mul_right q this; omega
  · obtain ⟨m, rfl⟩ : ∃ m, M = m + q := ⟨M - q, by omega⟩
    have i := ih m (by omega)
    have : S q (fun t => g (m + t)) ≤ 1 := S_le_one (fun t _ => h₁ _) fun s t hs ht gs gt => by
      have h := h₂ _ _ gs gt
      have e : ∀ s t, s ≤ t → t < q → (m + s) % q = (m + t) % q → s = t := by
        intro s t hst ht h
        have h' := Nat.sub_mod_eq_zero_of_mod_eq h.symm
        rw [show m + t - (m + s) = t - s by omega, Nat.mod_eq_of_lt (by omega)] at h'; omega
      rcases Nat.le_total s t with h' | h'
      · exact e s t h' ht h
      · exact (e t s h' hs h.symm).symm
    rw [S_append, Nat.add_mul]
    have := Nat.mul_le_mul_right q this; omega

/-- `g` summed over the pairs of size `s`. -/
def row (g : Nat → Nat → Nat) (s : Nat) : Nat := S (s + 1) fun p => g p (s - p)

/-- `g` summed over the pairs of sizes `N, ..., N + M - 1`. -/
def total (g : Nat → Nat → Nat) (N M : Nat) : Nat := S M fun i => row g (N + i)

theorem line_count {a b : Nat} {g : Nat → Nat → Nat} (L : Line a b g) (N M : Nat) :
    total g N M * (a + b) ≤ M + (a + b) := by
  have ha := L.ha
  obtain ⟨c, h⟩ := L.on
  have key : ∀ s p, p < s + 1 → 0 < g p (s - p) → ((a + b : Nat) : Int) * p = b * s - c := by
    intro s p hp hg
    have := h _ _ hg
    obtain ⟨r, rfl⟩ : ∃ r, s = p + r := ⟨s - p, by omega⟩
    rw [show p + r - p = r by omega] at this
    push_cast; grind
  refine S_spaced (a + b) (by omega) (fun i => ?_) (fun i j gi gj => ?_) M
  · refine S_le_one (fun p _ => L.le _ _) fun p p' hp hp' h₁ h₂ => ?_
    have e := (key _ _ hp h₁).trans (key _ _ hp' h₂).symm
    have := Int.eq_of_mul_eq_mul_left (by omega) e
    omega
  · obtain ⟨p, hp, h₁⟩ := TM.FairShare.S_pos gi
    obtain ⟨p', hp', h₂⟩ := TM.FairShare.S_pos gj
    have e₁ := key _ _ hp h₁
    have e₂ := key _ _ hp' h₂
    have d : ((a + b : Nat) : Int) ∣ (b : Int) * ((i : Int) - j) := ⟨(p : Int) - p', by push_cast at e₁ e₂ ⊢; grind⟩
    have co : Int.gcd ((a + b : Nat) : Int) (b : Int) = 1 := by
      have := L.co
      rw [Nat.coprime_iff_gcd_eq_one] at this
      show Nat.gcd (a + b) b = 1
      simpa using this
    have d' : ((a + b : Nat) : Int) ∣ (i : Int) - j := by
      rw [← Int.natAbs_dvd_natAbs] at d ⊢
      rw [Int.natAbs_mul] at d
      exact Nat.Coprime.dvd_of_dvd_mul_left co d
    have h₃ : (i : Int) % ((a + b : Nat) : Int) = (j : Int) % ((a + b : Nat) : Int) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd d')
    exact_mod_cast h₃

theorem row_add (g h : Nat → Nat → Nat) (s : Nat) : row (fun p r => g p r + h p r) s = row g s + row h s := S_plus _ _ _

theorem total_add (g h : Nat → Nat → Nat) (N M : Nat) : total (fun p r => g p r + h p r) N M = total g N M + total h N M := by
  unfold total; rw [← S_plus]; exact S_congr (fun i => row_add g h _) M

/-! ## The sum over all sequences of moves -/

theorem sq_nonneg (x : Rat) : 0 ≤ x * x := by
  rcases Rat.le_total (a := 0) (b := x) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -x) (b := -x) (by grind) (by grind); grind

theorem inv_mix (x y c : Rat) (hx : 0 < x) (hy : 0 < y) (hc : 0 < c) :
    (1 + c) * (1 + c) * (x + c * y)⁻¹ ≤ x⁻¹ + c * y⁻¹ := by
  have hz : 0 < x + c * y := by have := Rat.mul_pos hc hy; grind
  have h₁ : x * x⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have h₂ : y * y⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have h₃ : (x + c * y) * (x + c * y)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have p := Rat.mul_pos hc (Rat.mul_pos (Rat.mul_pos (Rat.inv_pos.2 hx) (Rat.inv_pos.2 hy)) (Rat.inv_pos.2 hz))
  have q := Rat.mul_nonneg (sq_nonneg (x - y)) (Rat.le_of_lt p)
  generalize (x + c * y)⁻¹ = w at *
  generalize x⁻¹ = u at *
  generalize y⁻¹ = v at *
  have e : u + c * v - (1 + c) * (1 + c) * w = (x - y) * (x - y) * (c * (u * v * w)) := by grind
  grind

/-- An upper bound for the sum of `1 / (a + b)` over all moves in front. -/
def pot (a b : Rat) : Rat := (82 * (a + b)⁻¹ + 84 * (a + 2 * b)⁻¹ + 25 * (a + 3 * b)⁻¹) / 20

theorem inv_scale (c x : Rat) : (c * x)⁻¹ = c⁻¹ * x⁻¹ := by rw [Rat.inv_mul_rev, Rat.mul_comm]

theorem pot_step (a b : Rat) (ha : 0 < a) (hb : 0 < b) :
    (a + b)⁻¹ + pot (2 * a + b) b + pot a (a + 4 * b) ≤ pot a b := by
  have m₁ := inv_mix (a + b) (a + 2 * b) 1 (by grind) (by grind) (by decide)
  have m₂ := inv_mix (a + 2 * b) (a + 3 * b) 2 (by grind) (by grind) (by decide)
  have pA : 0 < (a + b)⁻¹ := Rat.inv_pos.2 (by grind)
  have pB : 0 < (a + 2 * b)⁻¹ := Rat.inv_pos.2 (by grind)
  have pC : 0 < (a + 3 * b)⁻¹ := Rat.inv_pos.2 (by grind)
  unfold pot
  rw [show 2 * a + b + b = 2 * (a + b) by grind, show 2 * a + b + 3 * b = 2 * (a + 2 * b) by grind,
    show 2 * a + b + 2 * b = a + b + 1 * (a + 2 * b) by grind, show a + (a + 4 * b) = 2 * (a + 2 * b) by grind,
    show a + 2 * (a + 4 * b) = a + 2 * b + 2 * (a + 3 * b) by grind, show a + 3 * (a + 4 * b) = 4 * (a + 3 * b) by grind,
    inv_scale 2 (a + b), inv_scale 2 (a + 2 * b), inv_scale 4]
  grind

theorem pot_nonneg (a b : Rat) (ha : 0 < a) (hb : 0 < b) : 0 ≤ pot a b := by
  have pA : 0 < (a + b)⁻¹ := Rat.inv_pos.2 (by grind)
  have pB : 0 < (a + 2 * b)⁻¹ := Rat.inv_pos.2 (by grind)
  have pC : 0 < (a + 3 * b)⁻¹ := Rat.inv_pos.2 (by grind)
  unfold pot; grind

theorem T_count (N M : Nat) : ∀ (k a b : Nat) (g : Nat → Nat → Nat), Line a b g →
    ((total (T k g) N M : Nat) : Rat) + 1 ≤ M * pot a b + ((2 ^ k : Nat) : Rat)
  | 0, a, b, g, L => by
    have ha := L.ha
    have hb := L.hb
    have : total (T 0 g) N M = 0 := by
      have : T 0 g = fun _ _ => 0 := rfl
      rw [this]; simp [total, row, S_const]
    rw [this]
    have h := Rat.mul_nonneg (Rat.natCast_nonneg (a := M)) (pot_nonneg a b (by exact_mod_cast (by omega : 0 < a)) (by exact_mod_cast (by omega : 0 < b)))
    push_cast; grind
  | k + 1, a, b, g, L => by
    have ha := L.ha
    have hb := L.hb
    have pa : (0 : Rat) < a := by exact_mod_cast (by omega : 0 < a)
    have pb : (0 : Rat) < b := by exact_mod_cast (by omega : 0 < b)
    have i₁ := T_count N M k _ _ _ (line_dbl L)
    have i₂ := T_count N M k _ _ _ (line_rst L)
    have l : ((total g N M : Nat) : Rat) * (a + b) ≤ M + (a + b) := by exact_mod_cast line_count L N M
    have e : total (T (k + 1) g) N M = total g N M + total (T k (dbl g)) N M + total (T k (rst g)) N M := by
      have : T (k + 1) g = fun p r => (g p r + T k (dbl g) p r) + T k (rst g) p r := rfl
      rw [this, total_add, total_add]
    rw [e, Nat.pow_succ]
    have s := pot_step a b pa pb
    have pz : 0 < ((a : Rat) + b)⁻¹ := Rat.inv_pos.2 (by grind)
    have hz : ((a : Rat) + b) * ((a : Rat) + b)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
    have l' := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt pz)
    have s' := Rat.mul_le_mul_of_nonneg_left s (Rat.natCast_nonneg (a := M))
    push_cast at i₁ i₂ l' s' ⊢
    generalize pot (2 * (a : Rat) + b) b = u at *
    generalize pot (a : Rat) (a + 4 * b) = v at *
    generalize ((a : Rat) + b)⁻¹ = w at *
    have l'' : ((total g N M : Nat) : Rat) ≤ M * w + 1 := by
      have e₁ : ((total g N M : Nat) : Rat) * (a + b) * w = (total g N M : Nat) * ((a + b) * w) := Rat.mul_assoc _ _ _
      have e₂ : ((M : Rat) + (a + b)) * w = M * w + (a + b) * w := Rat.add_mul _ _ _
      rw [e₁, e₂, hz] at l'; grind
    grind

theorem pot_one : pot 1 1 ≤ 4 := by decide +kernel

theorem S_le {g h : Nat → Nat} : ∀ {n}, (∀ t, t < n → g t ≤ h t) → S n g ≤ S n h
  | 0, _ => Nat.le_refl _
  | n + 1, e => Nat.add_le_add (S_le fun t ht => e t (by omega)) (e n (by omega))

/-- **The count.**  Among all pairs `(p, r)` with `N ≤ p + r < N + M`, fewer than `4 M + 2^k` meet the special pair `r = p + e` (`e = 0`
or `1`) within `k` steps. -/
theorem count (e : Nat) (he : e ≤ 1) (k N M : Nat) : total (meets e k) N M < 4 * M + 2 ^ k := by
  have h := T_count N M k 1 1 _ (line_hit e)
  have h₁ : total (meets e k) N M ≤ total (T k (hit e)) N M := S_le fun _ _ => S_le fun _ _ => meets_le e he k _ _
  have h₂ := Rat.mul_le_mul_of_nonneg_left pot_one (Rat.natCast_nonneg (a := M))
  have h₃ : ((total (T k (hit e)) N M + 1 : Nat) : Rat) ≤ ((4 * M + 2 ^ k : Nat) : Rat) := by
    push_cast at h h₂ ⊢; grind
  have : total (T k (hit e)) N M + 1 ≤ 4 * M + 2 ^ k := by exact_mod_cast h₃
  omega

/-! ## What it says about the machine -/

/-- The first `k` steps of `f`. -/
def go : Nat → Nat × Nat → Option (Nat × Nat)
  | 0, x => some x
  | k + 1, x => (f x).bind (go k)

/-- 1 if the machine halts from `W p 0 r` within `k` steps of the map. -/
def halts (k p r : Nat) : Nat := if go k (p, r) = none then 1 else 0

theorem halts_le : ∀ k p r, halts k p r ≤ meets 1 k p r + meets 0 k p r
  | 0, _, _ => by simp [halts, go]
  | k + 1, p, r => by
    have h₁ : ∀ x, halts k x.1 x.2 = if go k x = none then 1 else 0 := fun _ => rfl
    by_cases a : p + 2 ≤ r
    · have : f (p, r) = some (2 * p + 2, r - p - 1) := by simp [f, a]
      have i := halts_le k (2 * p + 2) (r - p - 1)
      simp only [meets, ite_eq_right (show ¬ r = p + 1 by omega), ite_eq_right (show ¬ r = p + 0 by omega), ite_eq_left a]
      simpa [halts, go, this] using i
    · by_cases b : r = p + 1
      · have : halts (k + 1) p r ≤ 1 := by unfold halts; split <;> omega
        simp only [meets, ite_eq_left b]; omega
      · by_cases c : r = p
        · have : halts (k + 1) p r ≤ 1 := by unfold halts; split <;> omega
          have h : meets 0 (k + 1) p r = 1 := by rw [meets, ite_eq_left (by omega)]
          omega
        · have : f (p, r) = some (p - r, 4 * r + 2) := by simp [f, b, c]; omega
          have i := halts_le k (p - r) (4 * r + 2)
          simp only [meets, ite_eq_right b, ite_eq_right (show ¬ r = p + 0 by omega), ite_eq_right a, ite_eq_left (show r < p by omega)]
          simpa [halts, go, this] using i

/-- **Few pairs halt.**  Of all pairs `(p, r)` with `N ≤ p + r < N + 2^k`, more than `N 2^k` in number, at most `10 · 2^k` halt within
`k` steps of the map: a share below `10 / N`. -/
theorem rare (k N : Nat) : total (halts k) N (2 ^ k) ≤ 10 * 2 ^ k := by
  have a := count 1 (by omega) k N (2 ^ k)
  have b := count 0 (by omega) k N (2 ^ k)
  have : total (halts k) N (2 ^ k) ≤ total (fun p r => meets 1 k p r + meets 0 k p r) N (2 ^ k) :=
    S_le fun _ _ => S_le fun _ _ => halts_le k _ _
  rw [total_add] at this
  omega

/-- The number of all pairs of these sizes. -/
theorem pairs (N M : Nat) : N * M ≤ total (fun _ _ => 1) N M := by
  have h : S M (fun _ => N) ≤ total (fun _ _ => 1) N M := S_le fun i _ => by
    show N ≤ S (N + i + 1) fun _ => 1
    rw [S_const]; omega
  rw [S_const, Nat.mul_comm] at h; exact h

/-- All other pairs run on: without a halt within `k` steps of the map, the machine makes at least `k` steps from `W p 0 r`. -/
theorem runs : ∀ {k p r : Nat}, 1 ≤ r → halts k p r = 0 → ∃ n c, k ≤ n ∧ steps n (W p 0 r) = some c
  | 0, _, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | k + 1, p, r, hr, h => by
    cases e : f (p, r) with
    | none => simp [halts, go, e] at h
    | some y =>
      obtain ⟨hy, n, hn, s⟩ := (map_step p r hr).1 y e
      have h' : halts k y.1 y.2 = 0 := by simpa [halts, go, e] using h
      obtain ⟨m, c, hm, s'⟩ := runs hy h'
      exact ⟨n + m, c, by omega, steps_seq trans s s'⟩

#print axioms rare
#print axioms runs

end H107208.Rare

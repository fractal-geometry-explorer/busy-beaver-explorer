import Arith.Size
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Binary splitting for `Σ z^(k+1) / (2k+1)`

Numbers `m 2^e` whose error is bounded by `r 2^e`. -/

namespace H97509
open Real

/-! ### Numbers with an error bound -/

structure Bn where
  m : ℕ
  r : ℕ
  e : ℕ

/-- `x` is between `m 2^e` and `(m + r) 2^e` -/
def Bn.Is (b : Bn) (x : ℝ) : Prop := (b.m:ℝ) * 2^b.e ≤ x ∧ x ≤ (b.m + b.r) * 2^b.e

/-- at most `w+1` bits are kept -/
def rnd (w m r e : ℕ) : Bn :=
  let l := Nat.log2 m
  if l ≤ w then ⟨m, r, e⟩ else let s := l - w; ⟨m >>> s, (r >>> s) + 2, e + s⟩

def Bn.mul (w : ℕ) (a b : Bn) : Bn := rnd w (a.m*b.m) (a.m*b.r + b.m*a.r + a.r*b.r) (a.e+b.e)

def Bn.add (a b : Bn) : Bn :=
  if a.e = b.e then ⟨a.m+b.m, a.r+b.r, a.e⟩ else
  if b.e ≤ a.e then let s := a.e - b.e; ⟨a.m + b.m >>> s, a.r + ((b.r >>> s) + 2), a.e⟩
  else let s := b.e - a.e; ⟨b.m + a.m >>> s, b.r + ((a.r >>> s) + 2), b.e⟩

theorem shr_is {m r e s : ℕ} {x : ℝ} (h : Bn.Is ⟨m, r, e⟩ x) : Bn.Is ⟨m >>> s, (r >>> s) + 2, e + s⟩ x := by
  obtain ⟨h1, h2⟩ := h
  simp only at h1 h2
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have p : 0 < 2^s := Nat.two_pow_pos s
  have a1 : m / 2^s * 2^s ≤ m := Nat.div_mul_le_self _ _
  have a2 := Nat.lt_div_mul_add (a := m) p
  have a3 := Nat.lt_div_mul_add (a := r) p
  have a4 : m + r ≤ (m/2^s + (r/2^s + 2)) * 2^s := by
    rw [Nat.add_mul, Nat.add_mul]; omega
  have b1 : ((m/2^s : ℕ):ℝ) * 2^s ≤ m := by exact_mod_cast a1
  have b4 : (m:ℝ) + r ≤ ((m/2^s : ℕ) + ((r/2^s + 2 : ℕ):ℝ)) * 2^s := by exact_mod_cast a4
  have q : (0:ℝ) < 2^e := by positivity
  constructor <;> simp only <;> rw [pow_add]
  · nlinarith
  · nlinarith

theorem rnd_is {w m r e : ℕ} {x : ℝ} (h : Bn.Is ⟨m, r, e⟩ x) : (rnd w m r e).Is x := by
  unfold rnd
  simp only
  split
  · exact h
  · exact shr_is h

theorem Bn.Is.nn {a : Bn} {x : ℝ} (h : a.Is x) : 0 ≤ x := le_trans (by positivity) h.1

theorem Bn.Is.mul {a b : Bn} {x y : ℝ} (w : ℕ) (ha : a.Is x) (hb : b.Is y) : (a.mul w b).Is (x*y) := by
  refine rnd_is ?_
  have hx := ha.nn
  have hy := hb.nn
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  constructor <;> simp only <;> push_cast <;> rw [pow_add]
  · calc (a.m:ℝ) * b.m * (2^a.e * 2^b.e) = (a.m * 2^a.e) * (b.m * 2^b.e) := by ring
      _ ≤ x * y := by gcongr
  · calc x * y ≤ ((a.m + a.r) * 2^a.e) * ((b.m + b.r) * 2^b.e) := by gcongr
      _ = _ := by ring

theorem add_is {m r m' r' e : ℕ} {x y : ℝ} (ha : Bn.Is ⟨m, r, e⟩ x) (hb : Bn.Is ⟨m', r', e⟩ y) : Bn.Is ⟨m+m', r+r', e⟩ (x+y) := by
  obtain ⟨a1, a2⟩ := ha
  obtain ⟨b1, b2⟩ := hb
  simp only at a1 a2 b1 b2
  constructor <;> simp only [Nat.cast_add] <;> nlinarith

theorem Bn.Is.add {a b : Bn} {x y : ℝ} (ha : a.Is x) (hb : b.Is y) : (a.add b).Is (x+y) := by
  obtain ⟨m, r, e⟩ := a
  obtain ⟨m', r', e'⟩ := b
  unfold Bn.add
  simp only
  split
  · rename_i h; subst h; exact add_is ha hb
  split
  · rename_i h
    have hb := shr_is (s := e - e') hb
    rw [Nat.add_sub_cancel' h] at hb
    exact add_is ha hb
  · rename_i h
    have ha := shr_is (s := e' - e) ha
    rw [Nat.add_sub_cancel' (by omega)] at ha
    rw [add_comm x]
    exact add_is hb ha

/-! ### Binary splitting -/

/-- `t/d` is the sum of `z^(k+1) / (2(a+k)+1)` for `k < n`, and `r/d = z^n`, where `z = p/q` -/
structure Spl (p q a n : ℕ) (r d t : ℝ) : Prop where
  pos : 0 < d
  r : r = ((p:ℝ)/q)^n * d
  t : t = (∑ k ∈ Finset.range n, ((p:ℝ)/q)^(k+1) / (2*(a+k)+1)) * d

theorem Spl.one {p q a : ℕ} (hq : 0 < q) : Spl p q a 1 ((p*(2*a+1) : ℕ):ℝ) ((q*(2*a+1) : ℕ):ℝ) p := by
  have : (0:ℝ) < q := by exact_mod_cast hq
  refine ⟨by positivity, ?_, ?_⟩ <;> simp <;> field_simp

theorem Spl.app {p q a n n' : ℕ} {r d t r' d' t' : ℝ} (h : Spl p q a n r d t) (h' : Spl p q (a+n) n' r' d' t') :
    Spl p q a (n+n') (r*r') (d*d') (t*d' + r*t') := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨k1, k2, k3⟩ := h'
  refine ⟨by positivity, by rw [h2, k2, pow_add]; ring, ?_⟩
  rw [Finset.sum_range_add, h3, k3, h2]
  have : ∑ x ∈ Finset.range n', ((p:ℝ)/q)^(n+x+1) / (2*(a+((n+x : ℕ):ℝ))+1) =
      ((p:ℝ)/q)^n * ∑ k ∈ Finset.range n', ((p:ℝ)/q)^(k+1) / (2*(((a+n : ℕ):ℝ)+k)+1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [add_assoc n k 1, pow_add _ n, ← add_assoc (a:ℝ)]; ring
  rw [this]; ring

/-- the first splittings, exact -/
def leaf (p q : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, a => let c := 2*a+1; (p*c, q*c, p)
  | h+1, a =>
    let u := leaf p q h a
    let v := leaf p q h (a + 2^h)
    (u.1*v.1, u.2.1*v.2.1, u.2.2*v.2.1 + u.1*v.2.2)

theorem leaf_ok {p q : ℕ} (hq : 0 < q) : ∀ h a, Spl p q a (2^h) ((leaf p q h a).1:ℝ) ((leaf p q h a).2.1:ℝ) ((leaf p q h a).2.2:ℝ)
  | 0, a => .one hq
  | h+1, a => by
    have := (leaf_ok (p := p) hq h a).app (leaf_ok (p := p) hq h (a+2^h))
    rw [Nat.pow_succ, Nat.mul_two]
    simpa [leaf] using this

structure Tb where
  r : Bn
  d : Bn
  t : Bn

instance : Inhabited Tb := ⟨⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩⟩

def Tb.join (w : ℕ) (u v : Tb) : Tb := ⟨u.r.mul w v.r, u.d.mul w v.d, (u.t.mul w v.d).add (u.r.mul w v.t)⟩

/-- the same, in parallel -/
def Tb.joinP (w : ℕ) (u v : Tb) : Tb :=
  let t1 := Task.spawn fun _ => u.t.mul w v.d
  let t2 := Task.spawn fun _ => u.r.mul w v.t
  let r := Task.spawn fun _ => u.r.mul w v.r
  let d := u.d.mul w v.d
  ⟨r.get, d, t1.get.add t2.get⟩

theorem joinP_eq (w : ℕ) (u v : Tb) : u.joinP w v = u.join w v := rfl

/-- `n 2^h0` terms from `a` on; more than `g 2^h0` terms are split between threads -/
def spl (w p q h0 g : ℕ) : ℕ → ℕ → ℕ → Tb
  | 0, _, _ => default
  | f+1, n, a =>
    if n ≤ 1 then let u := leaf p q h0 a; ⟨⟨u.1,0,0⟩,⟨u.2.1,0,0⟩,⟨u.2.2,0,0⟩⟩ else
    let n' := n/2
    if n ≤ g then (spl w p q h0 g f n' a).join w (spl w p q h0 g f (n-n') (a+n'*2^h0)) else
    let v := Task.spawn fun _ => spl w p q h0 g f (n-n') (a+n'*2^h0)
    let u := spl w p q h0 g f n' a
    u.joinP w v.get

def Tb.Ok (b : Tb) (p q a n : ℕ) : Prop := ∃ r d t, b.r.Is r ∧ b.d.Is d ∧ b.t.Is t ∧ Spl p q a n r d t

theorem Tb.Ok.join {w p q a n n' : ℕ} {u v : Tb} (hu : u.Ok p q a n) (hv : v.Ok p q (a+n) n') : (u.join w v).Ok p q a (n+n') := by
  obtain ⟨r, d, t, h1, h2, h3, h⟩ := hu
  obtain ⟨r', d', t', k1, k2, k3, k⟩ := hv
  exact ⟨_, _, _, h1.mul w k1, h2.mul w k2, (h3.mul w k2).add (h1.mul w k3), h.app k⟩

theorem spl_ok (w : ℕ) {p q : ℕ} (hq : 0 < q) (h0 g : ℕ) : ∀ f n a, 1 ≤ n → n ≤ 2^f → (spl w p q h0 g (f+1) n a).Ok p q a (n*2^h0) := by
  intro f
  induction f with
  | zero =>
    intro n a h1 h2
    obtain rfl : n = 1 := by omega
    unfold spl
    rw [Nat.one_mul]
    exact ⟨_, _, _, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, leaf_ok hq h0 a⟩
  | succ f ih =>
    intro n a h1 h2
    unfold spl
    split
    · obtain rfl : n = 1 := by omega
      rw [Nat.one_mul]
      exact ⟨_, _, _, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, leaf_ok hq h0 a⟩
    rename_i c
    rw [Nat.pow_succ] at h2
    have k1 := ih (n/2) a (by omega) (by omega)
    have k2 := ih (n - n/2) (a + n/2*2^h0) (by omega) (by omega)
    have k := k1.join (w := w) k2
    rw [← Nat.add_mul, show n/2 + (n - n/2) = n by omega] at k
    simp only [joinP_eq]
    split <;> exact k

/-! ### The whole series -/

/-- the series `Σ z^(k+1) / (2k+1)` -/
noncomputable def Ser (z : ℝ) : ℝ := ∑' k : ℕ, z^(k+1) / (2*k+1)

theorem ser_summable {z : ℝ} (h0 : 0 ≤ z) (h1 : z < 1) : Summable fun k : ℕ => z^(k+1) / (2*k+1) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) ((summable_geometric_of_lt_one h0 h1).mul_left z)
  rw [div_le_iff₀ (by positivity), pow_succ, mul_comm z]
  have : 0 ≤ z^k * z := by positivity
  nlinarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]

/-- what the first `n` terms leave -/
theorem ser_tail {z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ 1/2) (n : ℕ) :
    ∑ k ∈ Finset.range n, z^(k+1) / (2*(k:ℝ)+1) ≤ Ser z ∧ Ser z ≤ ∑ k ∈ Finset.range n, z^(k+1) / (2*(k:ℝ)+1) + z^n := by
  have hs := ser_summable h0 (by linarith)
  have e := hs.sum_add_tsum_nat_add n
  have t0 : 0 ≤ ∑' k : ℕ, z^(k+n+1) / (2*((k+n : ℕ):ℝ)+1) := tsum_nonneg fun k => by positivity
  have g := (summable_geometric_of_lt_one h0 (by linarith : z < 1))
  have t1 : ∑' k : ℕ, z^(k+n+1) / (2*((k+n : ℕ):ℝ)+1) ≤ ∑' k : ℕ, z^(n+1) * z^k := by
    refine Summable.tsum_le_tsum (fun k => ?_) ((summable_nat_add_iff n).mpr hs) (g.mul_left _)
    rw [div_le_iff₀ (by positivity), show k+n+1 = n+1+k by ring, pow_add]
    have : 0 ≤ z^(n+1) * z^k := by positivity
    nlinarith [(Nat.cast_nonneg (k+n) : (0:ℝ) ≤ ((k+n : ℕ):ℝ))]
  rw [tsum_mul_left, tsum_geometric_of_lt_one h0 (by linarith)] at t1
  have t2 : z^(n+1) * (1-z)⁻¹ ≤ z^n := by
    rw [mul_inv_le_iff₀ (by linarith), pow_succ]
    have : 0 ≤ z^n := by positivity
    nlinarith
  unfold Ser
  rw [← e]
  constructor <;> linarith

/-- `Σ z^(k+1)/(2k+1)` times `2^w`: lower bound and error.  `n 2^h0` terms, where `z^16 ≤ 2^(-c)`. -/
def ser (w p q h0 n : ℕ) : Option (ℕ × ℕ) :=
  let b := spl w p q h0 (n/24) 64 n 0
  let c := Nat.log2 (q^16 / p^16)
  let K := b.t.e + w - b.d.e
  let D := b.d.m + b.d.r
  if 2 * p ≤ q ∧ 1 ≤ n ∧ n ≤ 2^63 ∧ 4 ≤ h0 ∧ 1 ≤ p ∧ 1 ≤ b.d.m ∧ b.d.e ≤ b.t.e + w ∧ w ≤ c * (n * 2^(h0-4)) then
    let s := (b.t.m <<< K) / D
    some (s, ((s+1)*b.d.r + b.t.r <<< K) / b.d.m + 3)
  else none

theorem ser_ok {w p q h0 n s δ : ℕ} (h : ser w p q h0 n = some (s, δ)) :
    (s:ℝ) ≤ Ser ((p:ℝ)/q) * 2^w ∧ Ser ((p:ℝ)/q) * 2^w ≤ s + δ := by
  unfold ser at h
  simp only [Nat.shiftLeft_eq] at h
  split at h
  swap
  · cases h
  rename_i hh
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hh
  have ok := spl_ok w (p := p) (q := q) (by omega) h0 (n/24) 63 n 0 c2 c3
  generalize spl w p q h0 (n/24) 64 n 0 = b at *
  obtain ⟨r, d, t, -, ⟨d1, d2⟩, ⟨t1, t2⟩, ⟨d0, -, st⟩⟩ := ok
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hs, hδ⟩ := h
  have q0 : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have p0 : (0:ℝ) < p := by exact_mod_cast c5
  have z0 : 0 ≤ (p:ℝ)/q := by positivity
  have z1 : (p:ℝ)/q ≤ 1/2 := by
    rw [div_le_div_iff₀ q0 two_pos]
    have : ((2*p : ℕ):ℝ) ≤ q := by exact_mod_cast c1
    push_cast at this; linarith
  obtain ⟨a1, a2⟩ := ser_tail z0 z1 (n*2^h0)
  -- the tail
  have tail : ((p:ℝ)/q)^(n*2^h0) * 2^w ≤ 1 := by
    have h16 : 2^(Nat.log2 (q^16/p^16)) * p^16 ≤ q^16 := by
      refine le_trans (Nat.mul_le_mul_right _ (Nat.log2_self_le ?_)) (Nat.div_mul_le_self _ _)
      have := Nat.div_pos (Nat.pow_le_pow_left (by omega : p ≤ q) 16) (by positivity : 0 < p^16)
      omega
    generalize Nat.log2 (q^16/p^16) = c at *
    have h16' : (2:ℝ)^c * (p:ℝ)^16 ≤ (q:ℝ)^16 := by exact_mod_cast h16
    have hz : (2:ℝ)^c * ((p:ℝ)/q)^16 ≤ 1 := by
      rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]; exact h16'
    have e1 : n * 2^h0 = 16 * (n * 2^(h0-4)) := by
      obtain ⟨j, rfl⟩ : ∃ j, h0 = j + 4 := ⟨h0 - 4, by omega⟩
      rw [Nat.add_sub_cancel, Nat.pow_add]; ring
    calc ((p:ℝ)/q)^(n*2^h0) * 2^w ≤ ((p:ℝ)/q)^(n*2^h0) * 2^(c*(n*2^(h0-4))) := by
          gcongr; norm_num
      _ = (2^c * ((p:ℝ)/q)^16)^(n*2^(h0-4)) := by rw [e1, mul_pow, ← pow_mul, ← pow_mul, mul_comm]
      _ ≤ 1 := pow_le_one₀ (by positivity) hz
  -- the quotient
  have st' : t / d = ∑ k ∈ Finset.range (n*2^h0), ((p:ℝ)/q)^(k+1) / (2*(k:ℝ)+1) := by
    rw [st, mul_div_assoc, div_self d0.ne', mul_one]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
  rw [← st'] at a1 a2
  obtain ⟨K, hK⟩ : ∃ K, b.t.e + w = b.d.e + K := ⟨b.t.e + w - b.d.e, by omega⟩
  rw [show b.t.e + w - b.d.e = K by omega] at hs hδ
  rw [hs] at hδ
  have w0 : (0:ℝ) < 2^w := by positivity
  have e0 : (0:ℝ) < 2^b.d.e := by positivity
  have m0 : (0:ℝ) < b.d.m := by exact_mod_cast c6
  have eK : (2:ℝ)^b.t.e * 2^w = 2^b.d.e * 2^K := by rw [← pow_add, hK, pow_add]
  have k1 : s * (b.d.m + b.d.r) ≤ b.t.m * 2^K := by rw [← hs]; exact Nat.div_mul_le_self _ _
  have k2 : b.t.m * 2^K < (s+1) * (b.d.m + b.d.r) := by
    have := Nat.lt_div_mul_add (a := b.t.m * 2^K) (b := b.d.m + b.d.r) (by omega)
    rw [hs] at this; rw [Nat.add_mul, Nat.one_mul]; exact this
  have k3 : (s+1)*b.d.r + b.t.r * 2^K < (δ - 2) * b.d.m := by
    generalize (s+1)*b.d.r + b.t.r * 2^K = X at *
    have := Nat.lt_div_mul_add (a := X) (b := b.d.m) (by omega)
    rw [← hδ, show X / b.d.m + 3 - 2 = X / b.d.m + 1 from rfl, Nat.add_mul, Nat.one_mul]; exact this
  have δ2 : 3 ≤ δ := by rw [← hδ]; exact Nat.le_add_left _ _
  have k1 : (s:ℝ) * (b.d.m + b.d.r) ≤ b.t.m * 2^K := by exact_mod_cast k1
  have k23 : (b.t.m + b.t.r) * 2^K ≤ (s + 1 + (δ - 2)) * b.d.m := by
    rw [Nat.add_mul, Nat.add_mul (s+1)]
    rw [Nat.mul_add] at k2; omega
  have k23 : ((b.t.m:ℝ) + b.t.r) * 2^K ≤ (s + 1 + (δ - 2)) * b.d.m := by
    have : (((b.t.m + b.t.r) * 2^K : ℕ):ℝ) ≤ (((s + 1 + (δ - 2)) * b.d.m : ℕ):ℝ) := by exact_mod_cast k23
    push_cast [Nat.cast_sub (by omega : 2 ≤ δ)] at this; exact this
  have u1 : (s:ℝ) ≤ t / d * 2^w := by
    rw [div_mul_eq_mul_div, le_div_iff₀ d0]
    calc (s:ℝ) * d ≤ s * ((b.d.m + b.d.r) * 2^b.d.e) := by gcongr
      _ = (s * (b.d.m + b.d.r)) * 2^b.d.e := by ring
      _ ≤ (b.t.m * 2^K) * 2^b.d.e := by gcongr
      _ = b.t.m * (2^b.t.e * 2^w) := by rw [eK]; ring
      _ = (b.t.m * 2^b.t.e) * 2^w := by ring
      _ ≤ t * 2^w := by gcongr
  have s0 : (0:ℝ) ≤ s + 1 + (δ - 2) := by
    have : (3:ℝ) ≤ δ := by exact_mod_cast δ2
    have : (0:ℝ) ≤ s := Nat.cast_nonneg s
    linarith
  have u2 : t / d * 2^w ≤ s + 1 + (δ - 2) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ d0]
    calc t * 2^w ≤ ((b.t.m + b.t.r) * 2^b.t.e) * 2^w := by gcongr
      _ = (b.t.m + b.t.r) * (2^b.t.e * 2^w) := by ring
      _ = ((b.t.m + b.t.r) * 2^K) * 2^b.d.e := by rw [eK]; ring
      _ ≤ ((s + 1 + (δ - 2)) * b.d.m) * 2^b.d.e := by gcongr
      _ = (s + 1 + (δ - 2)) * (b.d.m * 2^b.d.e) := by ring
      _ ≤ _ := by gcongr
  have a1' := mul_le_mul_of_nonneg_right a1 w0.le
  have a2' := mul_le_mul_of_nonneg_right a2 w0.le
  rw [add_mul] at a2'
  constructor <;> linarith

#print axioms ser_ok

end H97509

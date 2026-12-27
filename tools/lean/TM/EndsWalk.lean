import TM.LeadWalk

/-!
# Many steps at once for maps on two numbers that read their last digits and compare them

`Map` is a map on a state `s` and two integers `(x, y)`.  A step reads `x` and `y` modulo `2^w`; the state and these remainders give a linear form
`α x + β y` and two branches (`Step`): one for a form of at least `c`, one for a form of at most `- c`.  A branch is a next state and an affine map
with the denominator `2^k` (`Br`).

The last digits decide the remainders of the next steps and the leading digits decide their comparisons, whatever the digits between are.  `jump`
computes what the steps do together, by halving both: half of the last and half of the leading digits give the first steps, these are applied to all
the digits, and the digits that are then certain give the rest.  `TM.LeadWalk` is the case without remainders.
Whatever holds for a walk that takes single steps (`Rule`) holds after a jump (`jump_sound`) and for `run`, which applies jumps to exact numbers.
-/

set_option autoImplicit false

namespace TM.EndsWalk

open LeadWalk (round norm)

/-- `(x, y) ↦ ((a x + b y + e) / 2^k, (c x + d y + f) / 2^k)`, the map `F` divided by `2^k`, and the next state. -/
structure Br (σ : Type) where
  s : σ
  F : LeadWalk.Aff
  k : Nat

structure Step (σ : Type) where
  α : Int
  β : Int
  hi : Br σ
  lo : Br σ

structure Map (σ : Type) where
  w : Nat
  c : Int
  step : σ → Nat → Nat → Step σ

variable {σ : Type}

/-- `P` holds after the branch. -/
def After (P : σ → Int → Int → Prop) (o : Br σ) (x y : Int) : Prop :=
  ∃ x' y', 2 ^ o.k * x' = o.F.fst x y ∧ 2 ^ o.k * y' = o.F.snd x y ∧ P o.s x' y'

/-- A property of the walk that single steps keep. -/
structure Rule (W : Map σ) (P : σ → Int → Int → Prop) : Prop where
  hi : ∀ s x y, P s x y → ∀ S, S = W.step s (x % 2 ^ W.w).toNat (y % 2 ^ W.w).toNat → W.c ≤ S.α * x + S.β * y → After P S.hi x y
  lo : ∀ s x y, P s x y → ∀ S, S = W.step s (x % 2 ^ W.w).toNat (y % 2 ^ W.w).toNat → S.α * x + S.β * y ≤ - W.c → After P S.lo x y

/-- `2^m x` is `p u` up to `u`. -/
def Near (m : Nat) (x p u : Int) : Prop := p * u - u ≤ 2 ^ m * x ∧ 2 ^ m * x ≤ p * u + u

/-- From every pair with the last digits `i`, `j` (`L` of them) and the leading digits `p`, `q` the walk comes to the image under `o`. -/
def Good (P : σ → Int → Int → Prop) (s : σ) (L : Nat) (i j p q : Int) (o : Br σ) : Prop :=
  ∀ (m : Nat) (u x y : Int), 2 ^ m ≤ u → Near m x p u → Near m y q u → (∃ z, x = i + 2 ^ L * z) → (∃ z, y = j + 2 ^ L * z) →
    P s x y → After P o x y

/-- First `F / 2^k`, then `G`. -/
def comp (F : LeadWalk.Aff) (k : Nat) (G : Br σ) : Br σ :=
  ⟨G.s, ⟨G.F.a * F.a + G.F.b * F.c, G.F.a * F.b + G.F.b * F.d, G.F.c * F.a + G.F.d * F.c, G.F.c * F.b + G.F.d * F.d,
    G.F.a * F.e + G.F.b * F.f + G.F.e <<< k, G.F.c * F.e + G.F.d * F.f + G.F.f <<< k⟩, k + G.k⟩

/-- Steps on short numbers, for the steps `F / 2^k` so far: `X`, `Y` are the images of the leading digits, `i`, `j` the last `L` digits now. -/
def base (W : Map σ) : Nat → Br σ → (L : Nat) → Int → Int → Int → Int → Br σ
  | 0, o, _, _, _, _, _ => o
  | n + 1, o, L, i, j, X, Y =>
    if L < W.w then o else
    let S := W.step o.s (i % 2 ^ W.w).toNat (j % 2 ^ W.w).toNat
    let E := ((S.α * o.F.a + S.β * o.F.c).natAbs + (S.α * o.F.b + S.β * o.F.d).natAbs : Nat)
    let D := S.α * X + S.β * Y
    let e := S.α * o.F.e + S.β * o.F.f
    let go (B : Br σ) : Br σ :=
      if L < B.k then o else
      base W n (comp o.F o.k B) (L - B.k) ((B.F.a * i + B.F.b * j + B.F.e) >>> B.k % 2 ^ (L - B.k)) ((B.F.c * i + B.F.d * j + B.F.f) >>> B.k % 2 ^ (L - B.k))
        (B.F.a * X + B.F.b * Y) (B.F.c * X + B.F.d * Y)
    if E ≤ D ∧ W.c * 2 ^ o.k ≤ D - E + e then go S.hi
    else if E ≤ - D ∧ W.c * 2 ^ o.k ≤ - D - E - e then go S.lo
    else o

def start (s : σ) : Br σ := ⟨s, .one, 0⟩

/-- The last `L` digits. -/
@[inline] def low (x : Int) (L : Nat) : Int := x % 2 ^ L

/-- The steps that the last `L` digits `i`, `j` and the leading digits `p`, `q` decide. -/
def jump (W : Map σ) : Nat → σ → Nat → Int → Int → Int → Int → Br σ
  | 0, s, L, i, j, p, q => base W 64 (start s) L i j p q
  | n + 1, s, L, i, j, p, q =>
    let K := (max p.natAbs q.natAbs).log2
    if K < 24 ∨ L < 24 then
      let l := min L 24
      base W 64 (start s) l (low i l) (low j l) p q
    else
    let h := K / 2
    let l := L / 2
    let o := jump W n s l (low i l) (low j l) (round p h) (round q h)
    if L < o.k then o else
    let l' := L - o.k
    let g := max ((norm o.F).log2 + 2) o.k
    comp o.F o.k (jump W n o.s l' (low ((o.F.a * i + o.F.b * j + o.F.e) >>> o.k) l') (low ((o.F.c * i + o.F.d * j + o.F.f) >>> o.k) l')
      (round (o.F.a * p + o.F.b * q) g) (round (o.F.c * p + o.F.d * q) g))

/-- Jumps on exact numbers, at most `n`, until both have more than `B` binary digits; a jump reads the last `r K / 16` digits of numbers with
`K` digits.  `one` makes a single step where the walk's own rules do not decide. -/
def run (W : Map σ) (r : Nat) (one : σ → Int → Int → Option (σ × Int × Int)) (B : Nat) : Nat → σ → Int → Int → Option (σ × Int × Int)
  | 0, _, _, _ => none
  | n + 1, s, x, y =>
    if B < x.natAbs.log2 ∧ B < y.natAbs.log2 then some (s, x, y) else
    let L := r * (max x.natAbs y.natAbs).log2 / 16
    let o := jump W 64 s L (low x L) (low y L) x y
    match one o.s (o.F.fst x y >>> o.k) (o.F.snd x y >>> o.k) with
    | none => none
    | some (s', x', y') => run W r one B n s' x' y'

/-! ## Proofs -/

theorem two_pos (m : Nat) : (0 : Int) < 2 ^ m := Int.pow_pos (by omega)

theorem one_le_mul {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := Int.mul_pos (by omega) (by omega)

/-- A linear form with a constant at a pair near `(p, q) u / 2^m`. -/
theorem form {m : Nat} {x y p q u : Int} (a b : Int) (hu : 2 ^ m ≤ u) (hx : Near m x p u) (hy : Near m y q u) :
    (a * p + b * q) * u - ((a.natAbs + b.natAbs : Nat) : Int) * u ≤ 2 ^ m * (a * x + b * y) ∧
    2 ^ m * (a * x + b * y) ≤ (a * p + b * q) * u + ((a.natAbs + b.natAbs : Nat) : Int) * u := by
  have h := LeadWalk.form a b (Int.le_trans (two_pos m) hu : (1 : Int) ≤ u) (x := 2 ^ m * x) (y := 2 ^ m * y) hx hy
  have e : a * (2 ^ m * x) + b * (2 ^ m * y) = 2 ^ m * (a * x + b * y) := by grind
  rwa [e] at h

/-- The same with the constant counted as an error. -/
theorem bound {m : Nat} {x y p q u N : Int} (a b e : Int) (hu : 2 ^ m ≤ u) (hx : Near m x p u) (hy : Near m y q u)
    (hN : ((a.natAbs + b.natAbs + e.natAbs : Nat) : Int) ≤ N) :
    (a * p + b * q) * u - N * u ≤ 2 ^ m * (a * x + b * y + e) ∧ 2 ^ m * (a * x + b * y + e) ≤ (a * p + b * q) * u + N * u := by
  have f := form a b hu hx hy
  have tp := two_pos m
  have m1 : ((e.natAbs : Nat) : Int) * 2 ^ m ≤ (e.natAbs : Int) * u := Int.mul_le_mul_of_nonneg_left hu (by omega)
  have m2 := Int.mul_le_mul_of_nonneg_right (show ((a.natAbs + b.natAbs : Nat) : Int) + (e.natAbs : Int) ≤ N by omega) (show 0 ≤ u by omega)
  have m3 := Int.mul_le_mul_of_nonneg_left (show e ≤ (e.natAbs : Int) by omega) (Int.le_of_lt tp)
  have m4 := Int.mul_le_mul_of_nonneg_left (show - (e.natAbs : Int) ≤ e by omega) (Int.le_of_lt tp)
  rw [Int.add_mul] at m2
  rw [Int.mul_neg, Int.mul_comm (2 ^ m) (e.natAbs : Int)] at m4
  rw [Int.mul_comm (2 ^ m) (e.natAbs : Int)] at m3
  rw [Int.mul_add]
  omega

/-- A quotient by `2^k` and its last digits. -/
theorem digits {L k : Nat} (hk : k ≤ L) {a b e x y i j x' : Int} (hx : ∃ z, x = i + 2 ^ L * z) (hy : ∃ z, y = j + 2 ^ L * z)
    (h : 2 ^ k * x' = a * x + b * y + e) : ∃ z, x' = (a * i + b * j + e) >>> k % 2 ^ (L - k) + 2 ^ (L - k) * z := by
  obtain ⟨z, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := hy
  have tp := two_pos k
  have e1 : (2 : Int) ^ L = 2 ^ k * 2 ^ (L - k) := by rw [← Int.pow_add]; congr 1; omega
  have e2 : a * i + b * j + e = 2 ^ k * (x' - 2 ^ (L - k) * (a * z + b * t)) := by
    rw [e1] at h; rw [Int.mul_sub, h]; grind
  rw [Int.shiftRight_eq_div_pow, e2, show (((2 : Nat) ^ k : Nat) : Int) = 2 ^ k by push_cast; rfl, Int.mul_ediv_cancel_left _ (by omega)]
  generalize hw : x' - 2 ^ (L - k) * (a * z + b * t) = v
  have hv := Int.emod_add_mul_ediv v (2 ^ (L - k))
  exact ⟨v / 2 ^ (L - k) + (a * z + b * t), by rw [Int.mul_add]; omega⟩

theorem after_comp {P : σ → Int → Int → Prop} {F : LeadWalk.Aff} {k : Nat} {G : Br σ} {x y x' y' : Int}
    (hx : 2 ^ k * x' = F.fst x y) (hy : 2 ^ k * y' = F.snd x y) (h : After P G x' y') : After P (comp F k G) x y := by
  obtain ⟨x₂, y₂, h1, h2, hp⟩ := h
  have hs : ∀ e : Int, e <<< k = e * 2 ^ k := fun e => by rw [Int.shiftLeft_eq]
  refine ⟨x₂, y₂, ?_, ?_, hp⟩
  · simp only [comp, LeadWalk.Aff.fst, LeadWalk.Aff.snd, hs, Int.pow_add] at *
    rw [Int.mul_assoc, h1]; grind
  · simp only [comp, LeadWalk.Aff.fst, LeadWalk.Aff.snd, hs, Int.pow_add] at *
    rw [Int.mul_assoc, h2]; grind

variable {W : Map σ} {P : σ → Int → Int → Prop}

/-- `Good`, with the last `L'` digits `i'`, `j'` of the image. -/
def Good' (P : σ → Int → Int → Prop) (s : σ) (L : Nat) (i j p q : Int) (o : Br σ) (L' : Nat) (i' j' : Int) : Prop :=
  ∀ (m : Nat) (u x y : Int), 2 ^ m ≤ u → Near m x p u → Near m y q u → (∃ z, x = i + 2 ^ L * z) → (∃ z, y = j + 2 ^ L * z) →
    P s x y → ∃ x' y', 2 ^ o.k * x' = o.F.fst x y ∧ 2 ^ o.k * y' = o.F.snd x y ∧ P o.s x' y' ∧
      (∃ z, x' = i' + 2 ^ L' * z) ∧ (∃ z, y' = j' + 2 ^ L' * z)

theorem Good'.good {s : σ} {L L' : Nat} {i j p q i' j' : Int} {o : Br σ} (h : Good' P s L i j p q o L' i' j') : Good P s L i j p q o := by
  intro m u x y hu hx hy hi hj hp
  obtain ⟨x', y', h1, h2, h3, -, -⟩ := h m u x y hu hx hy hi hj hp
  exact ⟨x', y', h1, h2, h3⟩

theorem emod_digits {L w : Nat} (hw : w ≤ L) (i z : Int) : (i + 2 ^ L * z) % 2 ^ w = i % 2 ^ w := by
  have e : (2 : Int) ^ L = 2 ^ w * 2 ^ (L - w) := by rw [← Int.pow_add]; congr 1; omega
  rw [e, Int.mul_assoc, Int.add_mul_emod_self_left]

/-- The comparison made on the leading digits holds for the image. -/
theorem compare {m k : Nat} {u x y p q x' y' c : Int} {F : LeadWalk.Aff} (α β : Int) (hu : 2 ^ m ≤ u) (hx : Near m x p u) (hy : Near m y q u)
    (h1 : 2 ^ k * x' = F.fst x y) (h2 : 2 ^ k * y' = F.snd x y) {E D : Int}
    (hE : (((α * F.a + β * F.c).natAbs + (α * F.b + β * F.d).natAbs : Nat) : Int) = E)
    (hD : D = (α * F.a + β * F.c) * p + (α * F.b + β * F.d) * q)
    (g1 : E ≤ D) (g2 : c * 2 ^ k ≤ D - E + (α * F.e + β * F.f)) : c ≤ α * x' + β * y' := by
  have f := (form (α * F.a + β * F.c) (α * F.b + β * F.d) hu hx hy).1
  rw [hE, ← hD, ← Int.sub_mul] at f
  have tm := two_pos m
  have tk := two_pos k
  have a1 := Int.mul_le_mul_of_nonneg_left hu (show 0 ≤ D - E by omega)
  have a2 := Int.mul_le_mul_of_nonneg_left g2 (Int.le_of_lt tm)
  have e : 2 ^ m * (2 ^ k * (α * x' + β * y')) =
      2 ^ m * ((α * F.a + β * F.c) * x + (α * F.b + β * F.d) * y) + 2 ^ m * (α * F.e + β * F.f) := by
    have : 2 ^ k * (α * x' + β * y') = α * (2 ^ k * x') + β * (2 ^ k * y') := by grind
    rw [this, h1, h2]; simp only [LeadWalk.Aff.fst, LeadWalk.Aff.snd]; grind
  have a3 : 2 ^ m * (2 ^ k * c) ≤ 2 ^ m * (2 ^ k * (α * x' + β * y')) := by
    rw [e]
    rw [Int.mul_add] at a2
    rw [Int.mul_comm (2 ^ k) c]
    rw [Int.mul_comm (D - E) (2 ^ m)] at a1
    omega
  exact Int.le_of_mul_le_mul_left (Int.le_of_mul_le_mul_left a3 tm) tk

theorem base_sound (hP : Rule W P) (s₀ : σ) (L₀ : Nat) (i₀ j₀ p q : Int) : ∀ n (o : Br σ) L i j X Y, X = o.F.a * p + o.F.b * q →
    Y = o.F.c * p + o.F.d * q → Good' P s₀ L₀ i₀ j₀ p q o L i j → Good P s₀ L₀ i₀ j₀ p q (base W n o L i j X Y) := by
  intro n
  induction n with
  | zero => intro o L i j X Y _ _ h; exact h.good
  | succ n ih =>
    intro o L i j X Y hX hY h
    simp only [base]
    split
    · exact h.good
    next hw =>
    generalize hS : W.step o.s (i % 2 ^ W.w).toNat (j % 2 ^ W.w).toNat = S
    have go : ∀ B : Br σ, (∀ (m : Nat) (u x y x' y' : Int), 2 ^ m ≤ u → Near m x p u → Near m y q u → 2 ^ o.k * x' = o.F.fst x y →
        2 ^ o.k * y' = o.F.snd x y → P o.s x' y' → S = W.step o.s (x' % 2 ^ W.w).toNat (y' % 2 ^ W.w).toNat → After P B x' y') →
        Good P s₀ L₀ i₀ j₀ p q (if L < B.k then o else
          base W n (comp o.F o.k B) (L - B.k) ((B.F.a * i + B.F.b * j + B.F.e) >>> B.k % 2 ^ (L - B.k))
            ((B.F.c * i + B.F.d * j + B.F.f) >>> B.k % 2 ^ (L - B.k)) (B.F.a * X + B.F.b * Y) (B.F.c * X + B.F.d * Y)) := by
      intro B hB
      split
      · exact h.good
      next hk =>
      apply ih
      · simp only [comp]; rw [hX, hY]; grind
      · simp only [comp]; rw [hX, hY]; grind
      · intro m u x y hu hx hy hi hj hp
        obtain ⟨x', y', h1, h2, h3, h4, h5⟩ := h m u x y hu hx hy hi hj hp
        obtain ⟨x₂, y₂, h6, h7, h8⟩ := hB m u x y x' y' hu hx hy h1 h2 h3 (by
          obtain ⟨z, rfl⟩ := h4
          obtain ⟨t, rfl⟩ := h5
          rw [emod_digits (by omega), emod_digits (by omega), hS])
        obtain ⟨x₃, y₃, h9, h10, -⟩ := after_comp h1 h2 ⟨x₂, y₂, h6, h7, h8⟩
        have c1 := digits (by omega) h4 h5 h6
        have c2 := digits (by omega) h4 h5 h7
        have e1 : 2 ^ (comp o.F o.k B).k * x₂ = (comp o.F o.k B).F.fst x y := by
          obtain ⟨a, b, r1, r2, r3, r4⟩ : ∃ a b, 2 ^ (comp o.F o.k B).k * a = (comp o.F o.k B).F.fst x y ∧
            2 ^ (comp o.F o.k B).k * b = (comp o.F o.k B).F.snd x y ∧ a = x₂ ∧ b = y₂ := after_comp (P := fun _ a b => a = x₂ ∧ b = y₂) h1 h2 ⟨x₂, y₂, h6, h7, rfl, rfl⟩
          rw [← r3]; exact r1
        have e2 : 2 ^ (comp o.F o.k B).k * y₂ = (comp o.F o.k B).F.snd x y := by
          obtain ⟨a, b, r1, r2, r3, r4⟩ : ∃ a b, 2 ^ (comp o.F o.k B).k * a = (comp o.F o.k B).F.fst x y ∧
            2 ^ (comp o.F o.k B).k * b = (comp o.F o.k B).F.snd x y ∧ a = x₂ ∧ b = y₂ := after_comp (P := fun _ a b => a = x₂ ∧ b = y₂) h1 h2 ⟨x₂, y₂, h6, h7, rfl, rfl⟩
          rw [← r4]; exact r2
        exact ⟨x₂, y₂, e1, e2, h8, c1, c2⟩
    split
    · next hc =>
      apply go
      intro m u x y x' y' hu hx hy h1 h2 h3 h4
      refine hP.hi _ _ _ h3 S h4 (compare S.α S.β hu hx hy h1 h2 rfl ?_ hc.1 hc.2)
      rw [hX, hY]; grind
    · split
      · next hc =>
        apply go
        intro m u x y x' y' hu hx hy h1 h2 h3 h4
        refine hP.lo _ _ _ h3 S h4 ?_
        have := compare (c := W.c) (E := (((S.α * o.F.a + S.β * o.F.c).natAbs + (S.α * o.F.b + S.β * o.F.d).natAbs : Nat) : Int))
          (D := - (S.α * X + S.β * Y)) (-S.α) (-S.β) hu hx hy h1 h2 ?_ ?_ hc.1 ?_
        · rw [Int.neg_mul, Int.neg_mul] at this; omega
        · rw [show -S.α * o.F.a + -S.β * o.F.c = -(S.α * o.F.a + S.β * o.F.c) by grind,
            show -S.α * o.F.b + -S.β * o.F.d = -(S.α * o.F.b + S.β * o.F.d) by grind, Int.natAbs_neg, Int.natAbs_neg]
        · rw [hX, hY]; grind
        · have := hc.2
          rw [Int.neg_mul, Int.neg_mul]; omega
      · exact h.good

theorem good_start (s : σ) (L : Nat) (i j p q : Int) : Good' P s L i j p q (start s) L i j := by
  intro m u x y _ _ _ hi hj h
  exact ⟨x, y, by simp only [start, LeadWalk.Aff.one, LeadWalk.Aff.fst]; omega, by simp only [start, LeadWalk.Aff.one, LeadWalk.Aff.snd]; omega, h, hi, hj⟩

theorem low_digits {L l : Nat} (hl : l ≤ L) {x i : Int} (h : ∃ z, x = i + 2 ^ L * z) : ∃ z, x = low i l + 2 ^ l * z := by
  obtain ⟨z, rfl⟩ := h
  have e : (2 : Int) ^ L = 2 ^ l * 2 ^ (L - l) := by rw [← Int.pow_add]; congr 1; omega
  have hv := Int.emod_add_mul_ediv i (2 ^ l)
  exact ⟨i / 2 ^ l + 2 ^ (L - l) * z, by simp only [low]; rw [e, Int.mul_add, Int.mul_assoc]; omega⟩

theorem near_round {m g : Nat} {x X u N : Int} (hg : 1 ≤ g) (hu : 1 ≤ u) (hN : N ≤ 2 ^ (g - 1))
    (h : X * u - N * u ≤ 2 ^ m * x ∧ 2 ^ m * x ≤ X * u + N * u) : Near m x (round X g) (2 ^ g * u) :=
  LeadWalk.near_round (x := 2 ^ m * x) hg hu hN h

theorem jump_sound (hP : Rule W P) : ∀ n s L i j p q, Good P s L i j p q (jump W n s L i j p q) := by
  intro n
  induction n with
  | zero =>
    intro s L i j p q
    exact base_sound hP s L i j p q 64 (start s) L i j p q (by simp only [start, LeadWalk.Aff.one]; omega)
      (by simp only [start, LeadWalk.Aff.one]; omega) (good_start s L i j p q)
  | succ n ih =>
    intro s L i j p q
    simp only [jump]
    split
    · have h := base_sound hP s (min L 24) (low i (min L 24)) (low j (min L 24)) p q 64 (start s) (min L 24) (low i (min L 24)) (low j (min L 24)) p q
        (by simp only [start, LeadWalk.Aff.one]; omega) (by simp only [start, LeadWalk.Aff.one]; omega) (good_start s _ _ _ p q)
      intro m u x y hu hx hy hi hj hp
      exact h m u x y hu hx hy (low_digits (Nat.min_le_left _ _) hi) (low_digits (Nat.min_le_left _ _) hj) hp
    next hK =>
    generalize hh : (max p.natAbs q.natAbs).log2 / 2 = h
    have hh1 : 1 ≤ h := by omega
    have g1 := ih s (L / 2) (low i (L / 2)) (low j (L / 2)) (round p h) (round q h)
    generalize jump W n s (L / 2) (low i (L / 2)) (low j (L / 2)) (round p h) (round q h) = o at g1 ⊢
    have G1 : Good P s L i j p q o := by
      intro m u x y hu hx hy hi hj hp
      have tm := two_pos m
      have ph : (1 : Int) ≤ 2 ^ h := two_pos h
      have ph' : (1 : Int) ≤ 2 ^ (h - 1) := two_pos (h - 1)
      have e : u ≤ 2 ^ h * u := by
        have := Int.mul_le_mul_of_nonneg_right ph (show 0 ≤ u by omega); omega
      refine g1 m (2 ^ h * u) x y (by omega) (near_round hh1 (by omega) ph' ?_) (near_round hh1 (by omega) ph' ?_)
        (low_digits (Nat.div_le_self _ _) hi) (low_digits (Nat.div_le_self _ _) hj) hp
      · obtain ⟨h1, h2⟩ := hx; omega
      · obtain ⟨h1, h2⟩ := hy; omega
    split
    · exact G1
    next hk =>
    generalize hg : max ((norm o.F).log2 + 2) o.k = g
    have g2 := ih o.s (L - o.k) (low ((o.F.a * i + o.F.b * j + o.F.e) >>> o.k) (L - o.k)) (low ((o.F.c * i + o.F.d * j + o.F.f) >>> o.k) (L - o.k))
      (round (o.F.a * p + o.F.b * q) g) (round (o.F.c * p + o.F.d * q) g)
    generalize jump W n o.s _ _ _ _ _ = o' at g2 ⊢
    intro m u x y hu hx hy hi hj hp
    have tm := two_pos m
    obtain ⟨x', y', h1, h2, h3⟩ := G1 m u x y hu hx hy hi hj hp
    have hn : ((norm o.F : Nat) : Int) ≤ 2 ^ (g - 1) := by
      have a := @Nat.lt_log2_self (norm o.F)
      have b : 2 ^ ((norm o.F).log2 + 1) ≤ 2 ^ (g - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have e : ((2 ^ (g - 1) : Nat) : Int) = 2 ^ (g - 1) := by push_cast; rfl
      omega
    have hs : ∀ z : Int, 2 ^ (m + o.k) * z = 2 ^ m * (2 ^ o.k * z) := by intro z; rw [Int.pow_add, Int.mul_assoc]
    refine after_comp h1 h2 (g2 (m + o.k) (2 ^ g * u) x' y' ?_ (near_round (by omega) (by omega) hn ?_) (near_round (by omega) (by omega) hn ?_)
      (digits (by omega) hi hj h1) (digits (by omega) hi hj h2) h3)
    · have a : (2 : Int) ^ o.k ≤ 2 ^ g := by
        have : 2 ^ o.k ≤ 2 ^ g := Nat.pow_le_pow_right (by omega) (by omega)
        exact_mod_cast this
      rw [Int.pow_add, Int.mul_comm]
      exact Int.mul_le_mul a hu (by omega) (by have := two_pos g; omega)
    · rw [hs, h1]; exact bound _ _ _ hu hx hy (by exact_mod_cast Nat.le_max_left _ _)
    · rw [hs, h2]; exact bound _ _ _ hu hx hy (by exact_mod_cast Nat.le_max_right _ _)

/-- What `run` returns has the property, and both numbers have more than `B` binary digits. -/
theorem run_sound (hP : Rule W P) {r : Nat} {one : σ → Int → Int → Option (σ × Int × Int)}
    (h1 : ∀ s x y s' x' y', P s x y → one s x y = some (s', x', y') → P s' x' y') (B : Nat) :
    ∀ n s x y s' x' y', P s x y → run W r one B n s x y = some (s', x', y') → P s' x' y' ∧ 2 ^ B ≤ x'.natAbs ∧ 2 ^ B ≤ y'.natAbs := by
  intro n
  induction n with
  | zero => intro s x y s' x' y' _ h; cases h
  | succ n ih =>
    intro s x y s' x' y' hp h
    simp only [run] at h
    split at h
    · next hb =>
      cases h
      have big : ∀ m : Nat, B < m.log2 → 2 ^ B ≤ m := by
        intro m hm
        have hm0 : m ≠ 0 := by intro h0; subst h0; simp at hm
        exact Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.log2_self_le hm0)
      exact ⟨hp, big _ hb.1, big _ hb.2⟩
    · split at h
      · cases h
      · next hq =>
        refine ih _ _ _ _ _ _ (h1 _ _ _ _ _ _ ?_ hq) h
        have self : ∀ (z : Int) (L : Nat), ∃ t, z = low z L + 2 ^ L * t := fun z L => ⟨z / 2 ^ L, (Int.emod_add_mul_ediv z (2 ^ L)).symm⟩
        obtain ⟨a, b, e1, e2, h3⟩ := jump_sound hP 64 s _ _ _ x y 0 1 x y (by omega) (by simp only [Near]; omega) (by simp only [Near]; omega)
          (self x _) (self y _) hp
        have back : ∀ (k : Nat) (t v : Int), 2 ^ k * t = v → v >>> k = t := by
          intro k t v h
          have := two_pos k
          rw [Int.shiftRight_eq_div_pow, ← h, show (((2 : Nat) ^ k : Nat) : Int) = 2 ^ k by push_cast; rfl, Int.mul_ediv_cancel_left _ (by omega)]
        rw [back _ _ _ e1, back _ _ _ e2]
        exact h3

end TM.EndsWalk

#print axioms TM.EndsWalk.run_sound

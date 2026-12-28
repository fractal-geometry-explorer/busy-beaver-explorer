/-!
# Many steps at once for maps on two numbers that are decided by comparing them

`Map` is a map on a state `s` and two integers `(x, y)`: if `x - y ≥ c` it applies `hi s`, if `x - y ≤ - c` it applies `lo s`; each is an affine
map of the plane with a next state.  (Pairs with `|x - y| < c` are left to the user: there the machine may halt.)

The leading digits of `x` and `y` decide the next steps, and these steps together are one affine map (`Out`).  `jump` finds it by halving:  the first
half of the digits gives the first half of the steps, these are applied to all the digits, and the digits that are then certain give the rest.
Whatever holds for a walk that takes single steps (`Rule`) holds after a jump (`jump_sound`), and for `run`, which applies jumps to exact numbers.
The time is a few products of long numbers for every halving, so it grows little faster than the number of digits, while the number of steps grows
with the number of digits.
-/

set_option autoImplicit false

namespace TM.LeadWalk

/-- `(x, y) ↦ (a x + b y + e, c x + d y + f)`. -/
structure Aff where
  a : Int
  b : Int
  c : Int
  d : Int
  e : Int
  f : Int

@[inline] def Aff.fst (F : Aff) (x y : Int) : Int := F.a * x + F.b * y + F.e
@[inline] def Aff.snd (F : Aff) (x y : Int) : Int := F.c * x + F.d * y + F.f

def Aff.one : Aff := ⟨1, 0, 0, 1, 0, 0⟩

/-- First `F`, then `G`. -/
def Aff.comp (F G : Aff) : Aff :=
  ⟨G.a * F.a + G.b * F.c, G.a * F.b + G.b * F.d, G.c * F.a + G.d * F.c, G.c * F.b + G.d * F.d,
   G.a * F.e + G.b * F.f + G.e, G.c * F.e + G.d * F.f + G.f⟩

theorem Aff.comp_fst (F G : Aff) (x y : Int) : (F.comp G).fst x y = G.fst (F.fst x y) (F.snd x y) := by
  simp only [Aff.comp, Aff.fst, Aff.snd]; grind

theorem Aff.comp_snd (F G : Aff) (x y : Int) : (F.comp G).snd x y = G.snd (F.fst x y) (F.snd x y) := by
  simp only [Aff.comp, Aff.fst, Aff.snd]; grind

structure Map (σ : Type) where
  c : Int
  hi : σ → σ × Aff
  lo : σ → σ × Aff

variable {σ : Type}

/-- A property of the walk that single steps keep. -/
structure Rule (W : Map σ) (P : σ → Int → Int → Prop) : Prop where
  hi : ∀ s x y, P s x y → W.c ≤ x - y → P (W.hi s).1 ((W.hi s).2.fst x y) ((W.hi s).2.snd x y)
  lo : ∀ s x y, P s x y → W.c ≤ y - x → P (W.lo s).1 ((W.lo s).2.fst x y) ((W.lo s).2.snd x y)

/-- `x` is `p u` up to `u`. -/
def Near (x p u : Int) : Prop := p * u - u ≤ x ∧ x ≤ p * u + u

structure Out (σ : Type) where
  s : σ
  F : Aff

/-- From every pair with the leading digits `p`, `q` the walk comes to the image under `o.F`. -/
def Good (P : σ → Int → Int → Prop) (s : σ) (p q : Int) (o : Out σ) : Prop :=
  ∀ u x y : Int, 1 ≤ u → Near x p u → Near y q u → P s x y → P o.s (o.F.fst x y) (o.F.snd x y)

/-- Steps on short numbers: `X = a p + b q`, `Y = c p + d q` for the map `F = (a, b, c, d, e, f)` so far. -/
def base (W : Map σ) : Nat → σ → Int → Int → Aff → Out σ
  | 0, s, _, _, F => ⟨s, F⟩
  | n + 1, s, X, Y, F =>
    let E := ((F.a - F.c).natAbs + (F.b - F.d).natAbs : Nat)
    let D := X - Y
    let k := F.e - F.f
    if E ≤ D ∧ W.c ≤ D - E + k then
      let (s', G) := W.hi s
      base W n s' (G.a * X + G.b * Y) (G.c * X + G.d * Y) (F.comp G)
    else if E ≤ - D ∧ W.c ≤ - D - E - k then
      let (s', G) := W.lo s
      base W n s' (G.a * X + G.b * Y) (G.c * X + G.d * Y) (F.comp G)
    else ⟨s, F⟩

/-- `x / 2^j`, rounded. -/
@[inline] def round (x : Int) (j : Nat) : Int := (x + (1 <<< (j - 1) : Nat)) >>> j

def norm (F : Aff) : Nat := max (F.a.natAbs + F.b.natAbs + F.e.natAbs) (F.c.natAbs + F.d.natAbs + F.f.natAbs)

/-- The steps that the leading digits `p`, `q` decide. -/
def jump (W : Map σ) : Nat → σ → Int → Int → Out σ
  | 0, s, p, q => base W 64 s p q .one
  | n + 1, s, p, q =>
    let K := (max p.natAbs q.natAbs).log2
    if K < 24 then base W 64 s p q .one else
    let h := K / 2
    let o := jump W n s (round p h) (round q h)
    let X := o.F.a * p + o.F.b * q
    let Y := o.F.c * p + o.F.d * q
    let j := (norm o.F).log2 + 2
    let o' := jump W n o.s (round X j) (round Y j)
    ⟨o'.s, o.F.comp o'.F⟩

/-- Jumps on exact numbers, at most `n`, until both have more than `B` binary digits.  `one` makes a single step where the walk's own rules do not
decide. -/
def run (W : Map σ) (one : σ → Int → Int → Option (σ × Int × Int)) (B : Nat) : Nat → σ → Int → Int → Option (σ × Int × Int)
  | 0, _, _, _ => none
  | n + 1, s, x, y =>
    if B < x.natAbs.log2 ∧ B < y.natAbs.log2 then some (s, x, y) else
    let o := jump W 64 s x y
    match one o.s (o.F.fst x y) (o.F.snd x y) with
    | none => none
    | some (s', x', y') => run W one B n s' x' y'

/-! ## Proofs -/

theorem near_add {x p u : Int} (h : Near x p u) : (x - p * u).natAbs ≤ u.natAbs := by
  obtain ⟨h1, h2⟩ := h; omega

theorem natAbs_mul_le (a e u : Int) (hu : 1 ≤ u) (he : e.natAbs ≤ u.natAbs) : -((a.natAbs : Int) * u) ≤ a * e ∧ a * e ≤ (a.natAbs : Int) * u := by
  have h : (a * e).natAbs ≤ a.natAbs * u.natAbs := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ he
  have h2 : ((a.natAbs * u.natAbs : Nat) : Int) = (a.natAbs : Int) * u := by rw [Int.natCast_mul, Int.natAbs_of_nonneg (by omega : 0 ≤ u)]
  omega

/-- A linear form at a pair near `(p u, q u)`. -/
theorem form {x y p q u : Int} (a b : Int) (hu : 1 ≤ u) (hx : Near x p u) (hy : Near y q u) :
    (a * p + b * q) * u - ((a.natAbs + b.natAbs : Nat) : Int) * u ≤ a * x + b * y ∧
    a * x + b * y ≤ (a * p + b * q) * u + ((a.natAbs + b.natAbs : Nat) : Int) * u := by
  have h1 := natAbs_mul_le a _ u hu (near_add hx)
  have h2 := natAbs_mul_le b _ u hu (near_add hy)
  have e1 : a * x + b * y = (a * p + b * q) * u + a * (x - p * u) + b * (y - q * u) := by grind
  have e2 : ((a.natAbs + b.natAbs : Nat) : Int) * u = (a.natAbs : Int) * u + (b.natAbs : Int) * u := by rw [Int.natCast_add, Int.add_mul]
  omega

theorem le_mul {k u : Int} (hk : 0 ≤ k) (hu : 1 ≤ u) : k ≤ k * u := by
  have := Int.mul_le_mul_of_nonneg_left hu hk; omega

variable {W : Map σ} {P : σ → Int → Int → Prop}

theorem base_sound (hP : Rule W P) (s₀ : σ) (p q : Int) : ∀ n s X Y F, X = F.a * p + F.b * q → Y = F.c * p + F.d * q →
    Good P s₀ p q ⟨s, F⟩ → Good P s₀ p q (base W n s X Y F) := by
  intro n
  induction n with
  | zero => intro s X Y F _ _ h; exact h
  | succ n ih =>
    intro s X Y F hX hY h
    simp only [base]
    have key : ∀ u x y : Int, 1 ≤ u → Near x p u → Near y q u →
        (X - Y) * u - (((F.a - F.c).natAbs + (F.b - F.d).natAbs : Nat) : Int) * u + (F.e - F.f) ≤ F.fst x y - F.snd x y ∧
        F.fst x y - F.snd x y ≤ (X - Y) * u + (((F.a - F.c).natAbs + (F.b - F.d).natAbs : Nat) : Int) * u + (F.e - F.f) := by
      intro u x y hu hx hy
      have := form (F.a - F.c) (F.b - F.d) hu hx hy
      have e1 : (F.a - F.c) * p + (F.b - F.d) * q = X - Y := by rw [hX, hY]; grind
      have e2 : F.fst x y - F.snd x y = (F.a - F.c) * x + (F.b - F.d) * y + (F.e - F.f) := by simp only [Aff.fst, Aff.snd]; grind
      rw [e1] at this; omega
    generalize hE : (((F.a - F.c).natAbs + (F.b - F.d).natAbs : Nat) : Int) = E at key ⊢
    split
    · next hc =>
      apply ih
      · simp only [Aff.comp]; rw [hX, hY]; grind
      · simp only [Aff.comp]; rw [hX, hY]; grind
      · intro u x y hu hx hy hp
        have k := (key u x y hu hx hy).1
        have m := le_mul (show 0 ≤ X - Y - E by omega) hu
        rw [Int.sub_mul] at m
        simp only [Aff.comp_fst, Aff.comp_snd]
        exact hP.hi _ _ _ (h u x y hu hx hy hp) (by omega)
    · split
      · next hc =>
        apply ih
        · simp only [Aff.comp]; rw [hX, hY]; grind
        · simp only [Aff.comp]; rw [hX, hY]; grind
        · intro u x y hu hx hy hp
          have k := (key u x y hu hx hy).2
          have m := le_mul (show 0 ≤ - (X - Y) - E by omega) hu
          rw [Int.sub_mul, Int.neg_mul] at m
          simp only [Aff.comp_fst, Aff.comp_snd]
          exact hP.lo _ _ _ (h u x y hu hx hy hp) (by omega)
      · exact h

theorem good_one (s : σ) (p q : Int) : Good P s p q ⟨s, .one⟩ := by
  intro u x y _ _ _ h
  simpa only [Aff.one, Aff.fst, Aff.snd, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add] using h

theorem round_near (x : Int) {j : Nat} (hj : 1 ≤ j) : round x j * 2 ^ j - 2 ^ (j - 1) ≤ x ∧ x ≤ round x j * 2 ^ j + 2 ^ (j - 1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp only [round, Nat.add_sub_cancel, Nat.shiftLeft_eq, Nat.one_mul, Int.shiftRight_eq_div_pow]
  have h0 : (0 : Int) < 2 ^ i := Int.pow_pos (by omega)
  have e : (((2 : Nat) ^ (i + 1) : Nat) : Int) = 2 * 2 ^ i := by push_cast; grind
  have e' : (((2 : Nat) ^ i : Nat) : Int) = 2 ^ i := by push_cast; rfl
  have e2 : (2 : Int) ^ (i + 1) = 2 * 2 ^ i := by grind
  rw [e, e', e2]
  have h1 := Int.mul_ediv_add_emod (x + 2 ^ i) (2 * 2 ^ i)
  have h2 := Int.emod_nonneg (x + 2 ^ i) (show (2 * 2 ^ i : Int) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (x + 2 ^ i) (show (0 : Int) < 2 * 2 ^ i by omega)
  rw [Int.mul_comm (2 * 2 ^ i) _] at h1
  omega

/-- A number known up to `N u` with `N ≤ 2^(j-1)` is near its leading digits. -/
theorem near_round {x X u N : Int} {j : Nat} (hj : 1 ≤ j) (hu : 1 ≤ u) (hN : N ≤ 2 ^ (j - 1)) (h : X * u - N * u ≤ x ∧ x ≤ X * u + N * u) :
    Near x (round X j) (2 ^ j * u) := by
  have hr := round_near X hj
  have e2 : (2 : Int) ^ j = 2 * 2 ^ (j - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel]; grind
  have a1 := Int.mul_le_mul_of_nonneg_right hr.1 (show 0 ≤ u by omega)
  have a2 := Int.mul_le_mul_of_nonneg_right hr.2 (show 0 ≤ u by omega)
  have a3 := Int.mul_le_mul_of_nonneg_right hN (show 0 ≤ u by omega)
  rw [Int.sub_mul, Int.mul_assoc] at a1
  rw [Int.add_mul, Int.mul_assoc] at a2
  have e3 : (2 : Int) ^ j * u = 2 * (2 ^ (j - 1) * u) := by rw [e2, Int.mul_assoc]
  simp only [Near]
  omega

theorem jump_sound (hP : Rule W P) : ∀ n s p q, Good P s p q (jump W n s p q) := by
  intro n
  induction n with
  | zero => intro s p q; exact base_sound hP s p q 64 s p q .one (by simp only [Aff.one]; omega) (by simp only [Aff.one]; omega) (good_one s p q)
  | succ n ih =>
    intro s p q
    simp only [jump]
    split
    · exact base_sound hP s p q 64 s p q .one (by simp only [Aff.one]; omega) (by simp only [Aff.one]; omega) (good_one s p q)
    · next hK =>
      generalize hh : (max p.natAbs q.natAbs).log2 / 2 = h
      have hh1 : 1 ≤ h := by omega
      have g1 := ih s (round p h) (round q h)
      generalize jump W n s (round p h) (round q h) = o at g1 ⊢
      generalize hj : (norm o.F).log2 + 2 = j
      have g2 := ih o.s (round (o.F.a * p + o.F.b * q) j) (round (o.F.c * p + o.F.d * q) j)
      generalize jump W n o.s _ _ = o' at g2 ⊢
      intro u x y hu hx hy hp
      simp only [Aff.comp_fst, Aff.comp_snd]
      have pj : (1 : Int) ≤ 2 ^ j := Int.pow_pos (by omega)
      have ph : (1 : Int) ≤ 2 ^ h := Int.pow_pos (by omega)
      have ph' : (1 : Int) ≤ 2 ^ (h - 1) := Int.pow_pos (by omega)
      have one_le : ∀ {a b : Int}, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun ha hb => Int.mul_pos (by omega) (by omega)
      have hn : ((norm o.F : Nat) : Int) ≤ 2 ^ (j - 1) := by
        have := @Nat.lt_log2_self (norm o.F)
        rw [← hj, show (norm o.F).log2 + 2 - 1 = (norm o.F).log2 + 1 by omega]
        have e : ((2 ^ ((norm o.F).log2 + 1) : Nat) : Int) = 2 ^ ((norm o.F).log2 + 1) := by push_cast; rfl
        omega
      have bound : ∀ (a b e : Int), a.natAbs + b.natAbs + e.natAbs ≤ norm o.F →
          (a * p + b * q) * u - (norm o.F : Int) * u ≤ a * x + b * y + e ∧ a * x + b * y + e ≤ (a * p + b * q) * u + (norm o.F : Int) * u := by
        intro a b e hle
        have f := form a b hu hx hy
        have m1 := le_mul (show (0 : Int) ≤ e.natAbs by omega) hu
        have m2 := Int.mul_le_mul_of_nonneg_right (show ((a.natAbs + b.natAbs : Nat) : Int) + (e.natAbs : Int) ≤ (norm o.F : Int) by omega)
          (show 0 ≤ u by omega)
        rw [Int.add_mul] at m2
        omega
      refine g2 (2 ^ j * u) _ _ (one_le pj hu)
        (near_round (by omega) hu hn (bound _ _ _ (Nat.le_max_left _ _)))
        (near_round (by omega) hu hn (bound _ _ _ (Nat.le_max_right _ _))) ?_
      refine g1 (2 ^ h * u) x y (one_le ph hu) (near_round hh1 hu ph' ?_) (near_round hh1 hu ph' ?_) hp
      · obtain ⟨h1, h2⟩ := hx; omega
      · obtain ⟨h1, h2⟩ := hy; omega

/-- What `run` returns has the property, and both numbers have more than `B` binary digits. -/
theorem run_sound (hP : Rule W P) {one : σ → Int → Int → Option (σ × Int × Int)}
    (h1 : ∀ s x y s' x' y', P s x y → one s x y = some (s', x', y') → P s' x' y') (B : Nat) :
    ∀ n s x y s' x' y', P s x y → run W one B n s x y = some (s', x', y') → P s' x' y' ∧ 2 ^ B ≤ x'.natAbs ∧ 2 ^ B ≤ y'.natAbs := by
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
        exact jump_sound hP 64 s x y 1 x y (by omega) (by simp only [Near]; omega) (by simp only [Near]; omega) hp

end TM.LeadWalk

#print axioms TM.LeadWalk.run_sound

import TM.LeadWalk

/-!
# Many steps at once for maps on two numbers that compare them with a third, which only doubles

`Map` is a map on a state `s` and three integers `(u, x, y)`.  Each state has a linear form in them and two branches: one for a form of at least
`c`, one for a form of at most `- c`.  A branch is a next state and a map that multiplies `u` by a power of two and sends `x` and `y` to linear
forms of the three numbers.

This is `TM.LeadWalk` with a scale `u`: an epoch that starts with a small number doubles it until it is as large as the other one, and the
power of two needed for that is `u` up to a few more doublings.  The leading digits of the three numbers decide the next steps, and `jump` finds
what these steps do together by halving.  Whatever holds for a walk that takes single steps (`Rule`) holds after a jump (`jump_sound`) and for
`run`, which applies jumps to exact numbers.
-/

set_option autoImplicit false

namespace TM.ScaleWalk

open LeadWalk (Near round near_add natAbs_mul_le le_mul round_near near_round)

/-- The form `u u + x x + y y + c`. -/
structure Row where
  u : Int
  x : Int
  y : Int
  c : Int

@[inline] def Row.at (r : Row) (u x y : Int) : Int := r.u * u + r.x * x + r.y * y + r.c

/-- `(u, x, y) ↦ (2^a u, X, Y)`. -/
structure Aff where
  a : Nat
  X : Row
  Y : Row

def Aff.one : Aff := ⟨0, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩⟩

/-- The form `r` after `F`. -/
def Row.after (r : Row) (F : Aff) : Row :=
  ⟨r.u <<< F.a + r.x * F.X.u + r.y * F.Y.u, r.x * F.X.x + r.y * F.Y.x, r.x * F.X.y + r.y * F.Y.y, r.x * F.X.c + r.y * F.Y.c + r.c⟩

/-- First `F`, then `G`. -/
def Aff.comp (F G : Aff) : Aff := ⟨F.a + G.a, G.X.after F, G.Y.after F⟩

theorem Row.after_at (r : Row) (F : Aff) (u x y : Int) : (r.after F).at u x y = r.at (2 ^ F.a * u) (F.X.at u x y) (F.Y.at u x y) := by
  simp only [Row.after, Row.at, Int.shiftLeft_eq]; grind

structure Br (σ : Type) where
  s : σ
  F : Aff

structure Step (σ : Type) where
  L : Row
  hi : Br σ
  lo : Br σ

structure Map (σ : Type) where
  c : Int
  step : σ → Step σ

variable {σ : Type}

/-- `P` after the branch. -/
def After (P : σ → Int → Int → Int → Prop) (o : Br σ) (u x y : Int) : Prop := P o.s (2 ^ o.F.a * u) (o.F.X.at u x y) (o.F.Y.at u x y)

/-- A property of the walk that single steps keep. -/
structure Rule (W : Map σ) (P : σ → Int → Int → Int → Prop) : Prop where
  hi : ∀ s u x y, P s u x y → W.c ≤ (W.step s).L.at u x y → After P (W.step s).hi u x y
  lo : ∀ s u x y, P s u x y → (W.step s).L.at u x y ≤ - W.c → After P (W.step s).lo u x y

/-- From every triple with the leading digits `r`, `p`, `q` the walk comes to the image under `o`. -/
def Good (P : σ → Int → Int → Int → Prop) (s : σ) (r p q : Int) (o : Br σ) : Prop :=
  ∀ v u x y : Int, 1 ≤ v → Near u r v → Near x p v → Near y q v → P s u x y → After P o u x y

@[inline] def Row.size (r : Row) : Nat := r.u.natAbs + r.x.natAbs + r.y.natAbs

/-- The form on leading digits. -/
@[inline] def Row.lead (l : Row) (r p q : Int) : Int := l.u * r + l.x * p + l.y * q

/-- Steps on short numbers, after the steps `o` so far. -/
def base (W : Map σ) (r p q : Int) : Nat → Br σ → Br σ
  | 0, o => o
  | n + 1, o =>
    let S := W.step o.s
    let l := S.L.after o.F
    let E := (l.size : Int)
    let D := l.lead r p q
    if E ≤ D ∧ W.c ≤ D - E + l.c then base W r p q n ⟨S.hi.s, o.F.comp S.hi.F⟩
    else if E ≤ - D ∧ W.c ≤ - D - E - l.c then base W r p q n ⟨S.lo.s, o.F.comp S.lo.F⟩
    else o

def norm (F : Aff) : Nat := max (2 ^ F.a) (max (F.X.size + F.X.c.natAbs) (F.Y.size + F.Y.c.natAbs))

/-- The steps that the leading digits `r`, `p`, `q` decide. -/
def jump (W : Map σ) : Nat → σ → Int → Int → Int → Br σ
  | 0, s, r, p, q => base W r p q 64 ⟨s, .one⟩
  | n + 1, s, r, p, q =>
    let K := (max r.natAbs (max p.natAbs q.natAbs)).log2
    if K < 24 then base W r p q 64 ⟨s, .one⟩ else
    let h := K / 2
    let o := jump W n s (round r h) (round p h) (round q h)
    let j := (norm o.F).log2 + 2
    let o' := jump W n o.s (round (r <<< o.F.a) j) (round (o.F.X.lead r p q) j) (round (o.F.Y.lead r p q) j)
    ⟨o'.s, o.F.comp o'.F⟩

/-- Jumps on exact numbers, at most `n`, until `y` has more than `B` binary digits. -/
def run (W : Map σ) (B : Nat) : Nat → σ → Int → Int → Int → Option (σ × Int × Int × Int)
  | 0, _, _, _, _ => none
  | n + 1, s, u, x, y =>
    if B < y.natAbs.log2 then some (s, u, x, y) else
    let o := jump W 64 s u x y
    run W B n o.s (u <<< o.F.a) (o.F.X.at u x y) (o.F.Y.at u x y)

/-! ## Proofs -/

/-- A linear form near the leading digits. -/
theorem form {v u x y r p q : Int} (l : Row) (hv : 1 ≤ v) (hu : Near u r v) (hx : Near x p v) (hy : Near y q v) :
    l.lead r p q * v - (l.size : Int) * v + l.c ≤ l.at u x y ∧ l.at u x y ≤ l.lead r p q * v + (l.size : Int) * v + l.c := by
  have h0 := natAbs_mul_le l.u _ v hv (near_add hu)
  have h1 := natAbs_mul_le l.x _ v hv (near_add hx)
  have h2 := natAbs_mul_le l.y _ v hv (near_add hy)
  have e1 : l.at u x y = l.lead r p q * v + l.u * (u - r * v) + l.x * (x - p * v) + l.y * (y - q * v) + l.c := by
    simp only [Row.at, Row.lead]; grind
  have e2 : (l.size : Int) * v = (l.u.natAbs : Int) * v + (l.x.natAbs : Int) * v + (l.y.natAbs : Int) * v := by
    simp only [Row.size]; rw [Int.natCast_add, Int.natCast_add, Int.add_mul, Int.add_mul]
  omega

variable {W : Map σ} {P : σ → Int → Int → Int → Prop}

theorem after_comp {o : Br σ} {F : Aff} {u x y : Int} (h : After P o (2 ^ F.a * u) (F.X.at u x y) (F.Y.at u x y)) :
    After P ⟨o.s, F.comp o.F⟩ u x y := by
  simp only [After, Aff.comp, Row.after_at] at h ⊢
  rw [Int.pow_add, Int.mul_comm (2 ^ F.a), Int.mul_assoc]; exact h

theorem base_sound (hP : Rule W P) (s₀ : σ) (r p q : Int) : ∀ n o, Good P s₀ r p q o → Good P s₀ r p q (base W r p q n o) := by
  intro n
  induction n with
  | zero => intro o h; exact h
  | succ n ih =>
    intro o h
    simp only [base]
    generalize hl : (W.step o.s).L.after o.F = l
    have key : ∀ v u x y : Int, 1 ≤ v → Near u r v → Near x p v → Near y q v →
        l.lead r p q * v - (l.size : Int) * v + l.c ≤ (W.step o.s).L.at (2 ^ o.F.a * u) (o.F.X.at u x y) (o.F.Y.at u x y) ∧
        (W.step o.s).L.at (2 ^ o.F.a * u) (o.F.X.at u x y) (o.F.Y.at u x y) ≤ l.lead r p q * v + (l.size : Int) * v + l.c := by
      intro v u x y hv hu hx hy
      rw [← Row.after_at, hl]; exact form l hv hu hx hy
    split
    · next hc =>
      refine ih _ fun v u x y hv hu hx hy hp => after_comp ?_
      have k := (key v u x y hv hu hx hy).1
      have m := le_mul (show 0 ≤ l.lead r p q - (l.size : Int) by omega) hv
      rw [Int.sub_mul] at m
      exact hP.hi _ _ _ _ (h v u x y hv hu hx hy hp) (by omega)
    split
    · next hc =>
      refine ih _ fun v u x y hv hu hx hy hp => after_comp ?_
      have k := (key v u x y hv hu hx hy).2
      have m := le_mul (show 0 ≤ - l.lead r p q - (l.size : Int) by omega) hv
      rw [Int.sub_mul, Int.neg_mul] at m
      exact hP.lo _ _ _ _ (h v u x y hv hu hx hy hp) (by omega)
    · exact h

theorem good_one (s : σ) (r p q : Int) : Good P s r p q ⟨s, .one⟩ := by
  intro v u x y _ _ _ _ h
  simpa only [After, Aff.one, Row.at, Int.one_mul, Int.zero_mul, Int.add_zero, Int.zero_add, Int.pow_zero] using h

theorem jump_sound (hP : Rule W P) : ∀ n s r p q, Good P s r p q (jump W n s r p q) := by
  intro n
  induction n with
  | zero => intro s r p q; exact base_sound hP s r p q 64 _ (good_one s r p q)
  | succ n ih =>
    intro s r p q
    simp only [jump]
    split
    · exact base_sound hP s r p q 64 _ (good_one s r p q)
    · next hK =>
      generalize hh : (max r.natAbs (max p.natAbs q.natAbs)).log2 / 2 = h
      have hh1 : 1 ≤ h := by omega
      have g1 := ih s (round r h) (round p h) (round q h)
      generalize jump W n s (round r h) (round p h) (round q h) = o at g1 ⊢
      generalize hj : (norm o.F).log2 + 2 = j
      have g2 := ih o.s (round (r <<< o.F.a) j) (round (o.F.X.lead r p q) j) (round (o.F.Y.lead r p q) j)
      generalize jump W n o.s _ _ _ = o' at g2 ⊢
      intro v u x y hv hu hx hy hp
      apply after_comp
      have pj : (1 : Int) ≤ 2 ^ j := Int.pow_pos (by omega)
      have ph : (1 : Int) ≤ 2 ^ h := Int.pow_pos (by omega)
      have ph' : (1 : Int) ≤ 2 ^ (h - 1) := Int.pow_pos (by omega)
      have one_le : ∀ {a b : Int}, 1 ≤ a → 1 ≤ b → 1 ≤ a * b := fun ha hb => Int.mul_pos (by omega) (by omega)
      have hn : ((norm o.F : Nat) : Int) ≤ 2 ^ (j - 1) := by
        have := @Nat.lt_log2_self (norm o.F)
        rw [← hj, show (norm o.F).log2 + 2 - 1 = (norm o.F).log2 + 1 by omega]
        have e : ((2 ^ ((norm o.F).log2 + 1) : Nat) : Int) = 2 ^ ((norm o.F).log2 + 1) := by push_cast; rfl
        omega
      have bound : ∀ l : Row, l.size + l.c.natAbs ≤ norm o.F →
          l.lead r p q * v - (norm o.F : Int) * v ≤ l.at u x y ∧ l.at u x y ≤ l.lead r p q * v + (norm o.F : Int) * v := by
        intro l hle
        have f := form l hv hu hx hy
        have m1 := le_mul (show (0 : Int) ≤ l.c.natAbs by omega) hv
        have m2 := Int.mul_le_mul_of_nonneg_right (show (l.size : Int) + (l.c.natAbs : Int) ≤ (norm o.F : Int) by omega) (show 0 ≤ v by omega)
        rw [Int.add_mul] at m2
        omega
      have e2 : (((2 : Nat) ^ o.F.a : Nat) : Int) = 2 ^ o.F.a := by push_cast; rfl
      have bu := bound ⟨2 ^ o.F.a, 0, 0, 0⟩ (by
        have : ((2 : Int) ^ o.F.a).natAbs = 2 ^ o.F.a := by rw [← e2]; exact Int.natAbs_natCast _
        simp only [Row.size, this, Int.natAbs_zero, Nat.add_zero]; exact Nat.le_max_left _ _)
      simp only [Row.at, Row.lead, Int.zero_mul, Int.add_zero] at bu
      rw [show (2 : Int) ^ o.F.a * r = r <<< o.F.a by rw [Int.shiftLeft_eq, Int.mul_comm]] at bu
      refine g2 (2 ^ j * v) _ _ _ (one_le pj hv) (near_round (by omega) hv hn bu)
        (near_round (by omega) hv hn (bound _ (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
        (near_round (by omega) hv hn (bound _ (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))) ?_
      refine g1 (2 ^ h * v) u x y (one_le ph hv) (near_round hh1 hv ph' ?_) (near_round hh1 hv ph' ?_) (near_round hh1 hv ph' ?_) hp
      · obtain ⟨h1, h2⟩ := hu; omega
      · obtain ⟨h1, h2⟩ := hx; omega
      · obtain ⟨h1, h2⟩ := hy; omega

/-- What `run` returns has the property, and `y` has more than `B` binary digits. -/
theorem run_sound (hP : Rule W P) (B : Nat) : ∀ n s u x y s' u' x' y', P s u x y → run W B n s u x y = some (s', u', x', y') →
    P s' u' x' y' ∧ 2 ^ B ≤ y'.natAbs := by
  intro n
  induction n with
  | zero => intro s u x y s' u' x' y' _ h; cases h
  | succ n ih =>
    intro s u x y s' u' x' y' hp h
    simp only [run] at h
    split at h
    · next hb =>
      cases h
      have hm0 : y.natAbs ≠ 0 := by intro h0; rw [h0] at hb; simp at hb
      exact ⟨hp, Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.log2_self_le hm0)⟩
    · refine ih _ _ _ _ _ _ _ _ ?_ h
      rw [Int.shiftLeft_eq, Int.mul_comm]
      exact jump_sound hP 64 s u x y 1 u x y (by omega) (by simp only [Near]; omega) (by simp only [Near]; omega) (by simp only [Near]; omega) hp

end TM.ScaleWalk

#print axioms TM.ScaleWalk.run_sound

import Arith.Middle

/-! # A bound for the level

`g` bounds the level after each block; it grows by 2 for an even block, by 3 for an odd one, and must stay above the size of
the block just read (`Bd`).  So along a climb of even blocks, whose sizes grow by 4.32 for two blocks, the counter catches up. -/

namespace H97509
open Real

variable {Dead : Nums → Prop}

/-- a block far below the level -/
theorem far_read {M a x : ℕ} (hx : 1 ≤ x) (hx' : x ≤ v (M+2) + 1) (ha : a + 10 ≤ v (M+2)) (y : List ℕ) :
    Mid (M+2) x (a :: y) (M+2+1+zc (M+2) (x%2)) (a+1+zc (M+2) (x%2)) y := by
  have hb : ∀ k i, i ≤ 3 → ¬ Bad (M+2+k) (a+i) := by
    intro k i hi
    have := v_mono (show M+2 ≤ M+2+k+1 by omega)
    have := v_mono (show M+2 ≤ M+2+k+3 by omega)
    unfold Bad; omega
  have hv : ∀ M, 3 ≤ v (M+2) := fun M => v_mono (show 2 ≤ M+2 by omega)
  have hi : ∀ M C : ℕ, (if v (M+2) < C then 3 else 1) = 1 ∨ (if v (M+2) < C then 3 else 1) = 3 := by intro M C; split <;> simp
  rcases Mid.climb (a := a) y hx hx' with ⟨p, g⟩ | ⟨p, g⟩
  · rw [show zc (M+2) (x%2) = 0 by unfold zc; exact ite_eq_left p]; exact g
  rw [zc_succ p]
  have g2 := g.trans (Go.zero (u := true) (M+1) a y (hb 0 0 (by omega)) (by simp)).mid
  have h1 := hi (M+1) a
  generalize (if v (M+1+2) < a then 3 else 1) = x1 at *
  rcases Mid.climb (M := M+1) (a := a+1) y (by omega) (by have := hv (M+1); omega : x1 ≤ v (M+1+2) + 1) with ⟨q, k⟩ | ⟨q, k⟩
  · rw [show zc (M+2+1) 1 = 0 by unfold zc; exact ite_eq_left (by rw [← q]; omega)]; exact g2.trans k
  rw [show x1 % 2 = 1 by omega] at q
  rw [zc_succ q]
  have g3 := (g2.trans k).trans (Go.zero (u := true) (M+2) (a+1) y (hb 1 1 (by omega)) (by simp)).mid
  have h2 := hi (M+2) (a+1)
  generalize (if v (M+2+2) < a+1 then 3 else 1) = x2 at *
  rcases Mid.climb (M := M+2) (a := a+1+1) y (by omega) (by have := hv (M+2); omega : x2 ≤ v (M+2+2) + 1) with ⟨r, k⟩ | ⟨r, k⟩
  · rw [show zc (M+2+1+1) 1 = 0 by unfold zc; exact ite_eq_left (by rw [← r]; omega)]; exact g3.trans k
  · exact absurd (by rw [show M+2+2 = M+1+2+1 by omega, pv_next q]; omega) r

/-- the counter goes up until it fits -/
theorem ups_all (y : List ℕ) : ∀ x l, 1 ≤ x → ∃ l' x', Mid l x y l' x' y ∧ l ≤ l' ∧ 1 ≤ x' ∧ x' ≤ v l' + 1 ∧ (l' = l ∧ x' = x ∨ v (l'-1) + 2 ≤ x) ∧
    x + v (l+1) ≤ x' + v (l'+1) := by
  intro x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    intro l hx
    by_cases h : v l + 2 ≤ x
    · obtain ⟨l', x', g, h1, h2, h3, h4, h5⟩ := ih (x - v l - 1) (by omega) (l+1) (by omega)
      refine ⟨l', x', (Go.up (u := true) y h).mid.trans g, by omega, h2, h3, .inr ?_, ?_⟩
      · rcases h4 with ⟨e, _⟩ | h4
        · rw [e]; exact h
        · omega
      · have := v_two l; have : v (l+1+1) = v (l+2) := rfl; omega
    · exact ⟨l, x, (Go.refl true _ _ _).mid, le_refl _, hx, by omega, .inl ⟨rfl, rfl⟩, le_refl _⟩

/-! ### Sizes and levels -/

theorem not_far {a l : ℕ} (hl : 46 ≤ l) (ha : 0 < a) (h : v l < a + 10) : (l:ℝ) ≤ th a + 1 := by
  by_contra c
  push Not at c
  have := lt_v (E := 3) (le_refl _) (by omega) ha (by have := ep_le (le_refl 3); linarith : th a ≤ l - ep 3)
  omega

/-- what the parity does to the growth of the level -/
def ps (l x : ℕ) : ℕ := if (l % 3 = 0 ∧ x % 2 = 1) ∨ (l % 3 = 2 ∧ x % 2 = 0) then 1 else 0

theorem ps_le (l x : ℕ) : ps l x ≤ 1 := by unfold ps; split <;> omega

theorem ps_step (l x a : ℕ) : l + 1 + zc l (x%2) + ps (l + 1 + zc l (x%2)) (a+1+zc l (x%2)) ≤ l + ps l x + 3 ∧
    (a % 2 = 0 → l + 1 + zc l (x%2) + ps (l + 1 + zc l (x%2)) (a+1+zc l (x%2)) ≤ l + ps l x + 2) := by
  have key : ∀ z, z = zc l (x%2) → l + 1 + z + ps (l + 1 + z) (a+1+z) ≤ l + ps l x + 3 ∧
      (a % 2 = 0 → l + 1 + z + ps (l + 1 + z) (a+1+z) ≤ l + ps l x + 2) := by
    intro z hz
    unfold zc pv at hz
    unfold ps
    rcases (by omega : l % 3 = 0 ∨ l % 3 = 1 ∨ l % 3 = 2) with hl | hl | hl <;>
      simp only [hl, show (l+1) % 3 = (l % 3 + 1) % 3 by omega, OfNat.ofNat_ne_zero, one_ne_zero, ite_true, ite_false, Nat.reduceAdd, Nat.reduceMod, zero_ne_one] at hz <;>
      (constructor <;> [skip; intro ha]) <;> repeat' split
    all_goals (try repeat' split at hz)
    all_goals omega
  exact key _ rfl

/-! ### One step and all steps -/

theorem L_two_le : L 2 ≤ 2 := by
  unfold L
  rw [Real.logb_le_iff_le_rpow one_lt_goldenRatio two_pos]
  have : goldenRatio ^ (2:ℝ) = goldenRatio + 1 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, goldenRatio_sq]
  rw [this]; linarith [phi_ge]

theorem th_le2 {a b : ℕ} (ha : 0 < a) (h : a ≤ 2 * b) : th a ≤ th b + 2 := by
  have h1 := th_mono ha h
  rw [th_mul two_pos (by omega)] at h1
  push_cast at h1
  linarith [L_two_le]

theorem th_le4 {a b : ℕ} (ha : 0 < a) (h : a ≤ 4 * b) : th a ≤ th b + 4 := by
  have hb : 0 < b := by omega
  have h1 := th_mono ha h
  rw [show 4 * b = 2 * (2 * b) by ring, th_mul two_pos (by omega), th_mul two_pos hb] at h1
  push_cast at h1
  linarith [L_two_le]

/-- the level `l`, with `x` that fits it, is bounded by `g`; `j` was added to the next block -/
structure J (g : ℝ) (l x j : ℕ) : Prop where
  low : 46 ≤ l
  x1 : 1 ≤ x
  x2 : x ≤ v l + 1
  j3 : j ≤ 3
  le : (l + ps l x : ℕ) + (if j = 0 then 0 else 2) ≤ g

theorem J.mono {g g' : ℝ} {l x j : ℕ} (h : J g l x j) (k : g ≤ g') : J g' l x j := ⟨h.low, h.x1, h.x2, h.j3, h.le.trans k⟩

/-- the level after a block, and how it follows from the bound before it -/
def Gr (g g' : ℝ) (a : ℕ) : Prop := (a % 2 = 0 ∧ g + 2 ≤ g' ∨ g + 3 ≤ g') ∧ th a + 12 ≤ g'

/-! ### The size of a block against its level

After a block of kind `t` is used up it is at most `cb t / 100` times `v` of the new level, so that the next block is at most
`cn t' / 100` times `v`.  Hence only a block of 7 times the total (kind 2) can be as large as `2 v (l+3) - 1`. -/

def cb (t : ℕ) : ℕ := if t = 0 then 130 else if t = 1 then 193 else 226
def cn (t : ℕ) : ℕ := if t = 0 then 263 else if t = 1 then 797 else 1871

/-- `a` is none of the sizes `2 v k - 1`, also after small additions -/
def Far (a : ℕ) : Prop := ∀ k i, i ≤ 8 → a + i + 1 ≠ 2 * v k

theorem Tg.next {t a b t' V : ℕ} (h : Tg t a b t') (h1 : 100 * a ≤ cb t * V) : 100 * b ≤ cn t' * V := by
  unfold cb at h1; unfold cn
  rcases h with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ <;> unfold Near at h <;> simp at h1 ⊢ <;> omega

/-- how far the counter `T` goes up, and what remains of it -/
theorem ups_case {T m l x : ℕ} (hm : 40 ≤ m) (hl : m ≤ l) (hx : x ≤ v l + 1) (h : T + v (m+1) ≤ x + v (l+1)) :
    T ≤ v l + 1 ∨ (100000 * T ≤ 161811 * v l ∧ 161803 * v m ≤ 100000 * v l) ∨ (100000 * T ≤ 200020 * v l ∧ 261802 * v m ≤ 100000 * v l) ∨
      (100000 * T ≤ 223620 * v l ∧ 423600 * v m ≤ 100000 * v l) ∨ (100000 * T ≤ 238210 * v l ∧ 685400 * v m ≤ 100000 * v l) ∨
      1108900 * v m ≤ 100000 * v l := by
  have b := v_big hm
  have e1 := v_two m
  have e2 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
  have e3 : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
  have e4 : v (m+5) = v (m+4) + v (m+3) + 2 := rfl
  obtain ⟨-, l2, l3⟩ := levels m hm
  rcases (by omega : l = m ∨ l = m+1 ∨ l = m+2 ∨ l = m+3 ∨ l = m+4 ∨ m+5 ≤ l) with rfl | rfl | rfl | rfl | rfl | c
  · left; omega
  · right; left
    have : v (m+1+1) = v (m+2) := rfl
    omega
  · right; right; left
    have : v (m+2+1) = v (m+3) := rfl
    omega
  · right; right; right; left
    have : v (m+3+1) = v (m+4) := rfl
    omega
  · right; right; right; right; left
    have : v (m+4+1) = v (m+5) := rfl
    omega
  · right; right; right; right; right
    have := v_mono c
    omega

/-- one block used up -/
theorem after1 {t l m l' x a T : ℕ} (ht : t ≤ 2) (hl : 40 ≤ l) (hm : l + 1 ≤ m) (h : 100 * a ≤ cn t * v l) (hT : a ≤ T)
    (hl' : m ≤ l') (hx : x ≤ v l' + 1) (hu : T + v (m+1) ≤ x + v (l'+1)) : 100 * a ≤ cb t * v l' := by
  obtain ⟨b, l2, -⟩ := levels l hl
  have m1 := v_mono hm
  have m2 := v_mono hl'
  have u := ups_case (by omega) hl' hx hu
  clear hu
  unfold cn at h; unfold cb
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with rfl | rfl | rfl <;> simp at h ⊢ <;> omega

/-- two merged blocks used up -/
theorem after2 {t t' l m l' x a b T : ℕ} (r : Tg t a b t') (hl : 40 ≤ l) (hm : l + 1 ≤ m) (h : 100 * a ≤ cn t * v l) (hT : a + b ≤ T)
    (hl' : m ≤ l') (hx : x ≤ v l' + 1) (hu : T + v (m+1) ≤ x + v (l'+1)) : 100 * b ≤ cb t' * v l' := by
  obtain ⟨b, l2, -⟩ := levels l hl
  have m1 := v_mono hm
  have m2 := v_mono hl'
  have u := ups_case (by omega) hl' hx hu
  clear hu
  unfold cn at h; unfold cb
  rcases r with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ <;> unfold Near at r <;> simp at h ⊢ <;> omega

theorem stepJ (H : Rules Dead) {g g' : ℝ} {l x j a b : ℕ} (h : J g l x j) (hg : Gr g g' a) {t t' : ℕ} (r : Tg t a b t')
    (hn : 100 * a ≤ cn t * v l) (hf : t = 2 → Far a) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≤ 2 * b) :
    DeadAt Dead l x [a+j, b] ∨
    (∃ l' x' j', Mid l x [a+j, b] l' x' [b+j'] ∧ J g' l' x' j' ∧ a ≤ v (l'+2) ∧ 100 * a ≤ cb t * v l') ∨
    ∃ l' x', Mid l x [a+j, b] l' x' [] ∧ J (th b + 12) l' x' 0 ∧ a + b ≤ v (l'+2) ∧ 100 * b ≤ cb t' * v l' := by
  have ht : t ≤ 2 := by unfold Tg at r; omega
  have cb1 : 100 ≤ cb t := by unfold cb; split <;> (try split) <;> omega
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨M, rfl⟩ : ∃ M, l = M + 2 := ⟨l - 2, by omega⟩
  obtain ⟨g1, g2⟩ := hg
  have z2 := zc_le (M+2) (x%2)
  by_cases far : a + j + 10 ≤ v (M+2)
  · have k := far_read h2 h3 far [b]
    have st := ps_step (M+2) x (a+j)
    generalize zc (M+2) (x%2) = z at *
    have v1 := v_mono (show M+2 ≤ M+2+1+z by omega)
    have v2 := v_mono (show M+2+1+z ≤ M+2+1+z+2 by omega)
    refine .inr (.inl ⟨_, _, 0, k, ⟨by omega, by omega, by omega, by omega, ?_⟩, by omega, by
      have := Nat.mul_le_mul_right (v (M+2+1+z)) cb1; omega⟩)
    have p1 := ps_le (M+2+1+z) (a+j+1+z)
    simp only [ite_true, add_zero]
    by_cases hj : j = 0
    · subst hj
      simp only [ite_true, add_zero] at h5 st ⊢
      rcases g1 with ⟨e, g1⟩ | g1
      · have := st.2 e
        have : ((M + 2 + 1 + z + ps (M+2+1+z) (a+1+z) : ℕ):ℝ) ≤ ((M + 2 + ps (M+2) x + 2 : ℕ):ℝ) := by exact_mod_cast this
        push_cast at *; linarith
      · have := st.1
        have : ((M + 2 + 1 + z + ps (M+2+1+z) (a+1+z) : ℕ):ℝ) ≤ ((M + 2 + ps (M+2) x + 3 : ℕ):ℝ) := by exact_mod_cast this
        push_cast at *; linarith
    · rw [ite_eq_right hj] at h5
      have : ((M + 2 + 1 + z + ps (M+2+1+z) (a+j+1+z) : ℕ):ℝ) ≤ ((M + 2 + ps (M+2) x + 4 : ℕ):ℝ) := by exact_mod_cast (by omega)
      have g3 : g + 2 ≤ g' := by rcases g1 with ⟨_, g1⟩ | g1 <;> linarith
      push_cast at *; linarith
  · have big := v_big (m := M+2) (by omega)
    have n1 := not_far (a := a+j) h1 (by omega) (by omega)
    have n2 := th_le2 (a := a+j) (b := a) (by omega) (by omega)
    have hne : ∀ k i, M + 5 ≤ k → i ≤ 3 → a + j + i + 1 ≠ 2 * v k := by
      intro k i hk hi e
      rcases (by omega : t = 2 ∨ t ≤ 1) with c | c
      · exact hf c k (j+i) (by omega) (by omega)
      · obtain ⟨_, l2, _⟩ := levels (M+2) (by omega)
        have e2 := v_two (M+2)
        have e3 : v (M+5) = v (M+4) + v (M+3) + 2 := rfl
        have m1 := v_mono hk
        have : cn t ≤ 797 := by unfold cn; split <;> (try split) <;> omega
        have := Nat.mul_le_mul_right (v (M+2)) this
        simp only [Nat.add_assoc, Nat.reduceAdd] at *
        omega
    rcases read1 H (M := M) (a := a+j) (b := b) (by omega) h2 h3 ⟨a, b, j, 0, rfl, rfl, by omega, by omega, r.rat⟩ hb hne with d | ⟨c, j', c1, c3, hj', k⟩ | ⟨c, c1, c3, k⟩
    · exact .inl d
    · obtain ⟨l', x', k', q1, q2, q3, q4, q5⟩ := ups_all [b+j'] (a+j+c) (M+2+1+zc (M+2) (x%2)) (by omega)
      have hv : v (l'+2) = v (l'+1) + v l' + 2 := rfl
      refine .inr (.inl ⟨l', x', j', k.trans k', ⟨by omega, q2, q3, hj', ?_⟩, by omega, after1 ht (by omega) (by omega) hn (by omega) q1 q3 q5⟩)
      have p1 := ps_le l' x'
      have p2 : ((ps l' x' : ℕ):ℝ) ≤ 1 := by exact_mod_cast p1
      have b1 : (l':ℝ) ≤ th a + 8 := by
        rcases q4 with ⟨e, _⟩ | q4
        · have : (l':ℝ) ≤ ((M+2+3 : ℕ):ℝ) := by exact_mod_cast (by omega)
          push_cast at *; linarith
        · have n3 := not_far (a := a+j+c) (l := l'-1) (by omega) (by omega) (by omega)
          have n4 := th_le2 (a := a+j+c) (b := a) (by omega) (by omega)
          rw [Nat.cast_sub (by omega)] at n3; push_cast at n3; linarith
      push_cast; split <;> linarith
    · obtain ⟨l', x', k', q1, q2, q3, q4, q5⟩ := ups_all [] (a+j+b+c) (M+2+1+zc (M+2) (x%2)) (by omega)
      have hv : v (l'+2) = v (l'+1) + v l' + 2 := rfl
      refine .inr (.inr ⟨l', x', k.trans k', ⟨by omega, q2, q3, by omega, ?_⟩, by omega, after2 (T := a+j+b+c) r (by omega) (by omega) hn (by omega) q1 q3 q5⟩)
      have p1 := ps_le l' x'
      have p2 : ((ps l' x' : ℕ):ℝ) ≤ 1 := by exact_mod_cast p1
      have b0 : th a ≤ th b + 2 := th_le2 (by omega) hab
      have b1 : (l':ℝ) ≤ th b + 11 := by
        rcases q4 with ⟨e, _⟩ | q4
        · have : (l':ℝ) ≤ ((M+2+3 : ℕ):ℝ) := by exact_mod_cast (by omega)
          push_cast at *; linarith
        · have n3 := not_far (a := a+j+b+c) (l := l'-1) (by omega) (by omega) (by omega)
          have n4 := th_le4 (a := a+j+b+c) (b := b) (by omega) (by omega)
          rw [Nat.cast_sub (by omega)] at n3; push_cast at n3; linarith
      push_cast; simp; linarith

/-- the bound along a list of blocks -/
def Grs : ℝ → List ℕ → ℝ → Prop
  | g, [], g' => g ≤ g'
  | g, a :: l, g' => ∃ g1, Gr g g1 a ∧ Grs g1 l g'

/-- the blocks `w` behind `a`, which is of kind `t` -/
def Tn : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | t, a, c :: w => ∃ t', Tg t a c t' ∧ (t' = 2 → Far c) ∧ Tn t' c w

theorem Tg.pos {t a b t' : ℕ} (h : Tg t a b t') (ha : 1 ≤ a) : 1 ≤ b ∧ a ≤ 2 * b := by
  have := h.rat; unfold Rat Near at this; omega

theorem DeadAt.app {m x : ℕ} {l : List ℕ} (h : DeadAt Dead m x l) (y : List ℕ) : DeadAt Dead m x (l ++ y) := fun z N => by
  rw [List.append_assoc]; exact h _ _

/-- **Reading any number of blocks**: the machine halts, or comes to the last block `y`, or uses it up too (merged). -/
theorem traverse (H : Rules Dead) (y : ℕ) : ∀ (n : ℕ) (q : List ℕ), q.length ≤ n → ∀ (f t : ℕ) (g g' : ℝ) (l x j : ℕ), J g l x j → Grs g (f :: q) g' →
    1 ≤ f → 100 * f ≤ cn t * v l → (t = 2 → Far f) → Tn t f (q ++ [y]) →
    DeadAt Dead l x ((f+j) :: q ++ [y]) ∨
    (∃ l' x' j', Mid l x ((f+j) :: q ++ [y]) l' x' [y+j'] ∧ J g' l' x' j' ∧ (f :: q).getLast (by simp) ≤ v (l'+2)) ∨
    ∃ l' x', Mid l x ((f+j) :: q ++ [y]) l' x' [] ∧ J (th y + 12) l' x' 0 ∧ (f :: q).getLast (by simp) + y ≤ v (l'+2) := by
  intro n
  induction n with
  | zero =>
    intro q hq f t g g' l x j h hg h1 hn hf hc
    obtain rfl : q = [] := List.length_eq_zero_iff.mp (by omega)
    obtain ⟨g1, hg, h2⟩ := hg
    obtain ⟨t', r, _, _⟩ := hc
    obtain ⟨b1, ab⟩ := r.pos h1
    rcases stepJ H h hg r hn hf h1 b1 ab with d | ⟨l', x', j', k, h', e, _⟩ | ⟨l', x', k, h', e, _⟩
    · exact .inl d
    · exact .inr (.inl ⟨l', x', j', k, h'.mono h2, e⟩)
    · exact .inr (.inr ⟨l', x', by simpa using k, h', e⟩)
  | succ n ih =>
    intro q hq f t g g' l x j h hg h1 hn hf hc
    cases q with
    | nil => exact ih [] (by simp) f t g g' l x j h hg h1 hn hf hc
    | cons b q =>
      obtain ⟨g1, hg, g2, hg2, hg3⟩ := hg
      obtain ⟨t', r, hf', hc⟩ := hc
      obtain ⟨b1, ab⟩ := r.pos h1
      rcases stepJ H h hg r hn hf h1 b1 ab with d | ⟨l', x', j', k, h', e, s⟩ | ⟨l', x', k, h', e, s⟩
      · exact .inl (d.app (q ++ [y]))
      · have k' := k.app (q ++ [y])
        rcases ih q (by simpa using hq) b t' g1 g' l' x' j' h' ⟨g2, hg2, hg3⟩ b1 (r.next s) hf' hc with d | ⟨l2, x2, j2, k2, h2, e2⟩ | ⟨l2, x2, k2, h2, e2⟩
        · exact .inl (k'.dead H d)
        · exact .inr (.inl ⟨l2, x2, j2, k'.trans k2, h2, by simpa using e2⟩)
        · exact .inr (.inr ⟨l2, x2, k'.trans k2, h2, by simpa using e2⟩)
      · have k' := k.app (q ++ [y])
        have h'' := h'.mono hg2.2
        cases q with
        | nil => exact .inr (.inl ⟨l', x', 0, k', h''.mono hg3, by simp; omega⟩)
        | cons c q =>
          obtain ⟨t2, r2, hf2, hc'⟩ := hc
          rcases ih q (by simp at hq; omega) c t2 g2 g' l' x' 0 h'' hg3 (r2.pos b1).1 (r2.next s) hf2 hc' with d | ⟨l2, x2, j2, k2, h2, e2⟩ | ⟨l2, x2, k2, h2, e2⟩
          · exact .inl (k'.dead H d)
          · exact .inr (.inl ⟨l2, x2, j2, k'.trans k2, h2, by simpa using e2⟩)
          · exact .inr (.inr ⟨l2, x2, k'.trans k2, h2, by simpa using e2⟩)

#print axioms traverse

end H97509

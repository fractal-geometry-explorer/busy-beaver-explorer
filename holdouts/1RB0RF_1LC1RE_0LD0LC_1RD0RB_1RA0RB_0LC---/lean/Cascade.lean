import Race

/-!
# The race reduced to one counter value: 1RB0RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_0LC---

The argument of `Cascade.lean` in 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---, carried over to this machine's macro map
`astep` (complete here, with no simulated stretches).  The word's number `wn W`, the counter's value `lowv a G` and
their bit counts obey the same invariant `J`.  Every collision appends blocks to the word, so one bound covers them
all: the word after a collision outgrows the rest of the counter by at least two bits (`N_D`).  The anomaly
`[1, x]` with a one-unit counter writes `5 :: fresh x` and keeps the counter aligned.  The invariant fails only at a
one-block word `[2a+2]` whose counter is its low part `a` alone, with no gaps; hence `not_halts_of_no_pow`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H67116

open TM

theorem goodW_pos : ∀ {y : Nat} {V : List Nat}, goodW (y :: V) → 1 ≤ y
  | _, [], h => by have := h.2; omega
  | _, _ :: _, h => by have := h.1; omega

/-! ## The word's number and bit count -/

/-- The word's number (last block first): how many `phi` steps it lasts before it is a single block. -/
def wn : List Nat → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: V => 2 ^ ((x + 1) / 2) * wn (y :: V) + 2 ^ ((x - 1) / 2)

/-- The word's bit count: `(width - 2) / 2` for a valid word. -/
def bw : List Nat → Nat
  | [] => 0
  | [x] => (x - 2) / 2
  | x :: y :: V => (x + 1) / 2 + bw (y :: V)

theorem wn_cons (x y : Nat) (V : List Nat) :
    wn (x :: y :: V) = 2 ^ ((x + 1) / 2) * wn (y :: V) + 2 ^ ((x - 1) / 2) := rfl

theorem bw_cons (x y : Nat) (V : List Nat) : bw (x :: y :: V) = (x + 1) / 2 + bw (y :: V) := rfl

theorem wn_one (Y : List Nat) (hY : Y ≠ []) : wn (1 :: Y) = 2 * wn Y + 1 := by
  match Y, hY with
  | y :: V, _ => simp [wn_cons]

theorem wn_three (Y : List Nat) (hY : Y ≠ []) : wn (3 :: Y) = 4 * wn Y + 2 := by
  match Y, hY with
  | y :: V, _ => simp [wn_cons]

theorem wn_five (Y : List Nat) (hY : Y ≠ []) : wn (5 :: Y) = 8 * wn Y + 4 := by
  match Y, hY with
  | y :: V, _ => simp [wn_cons]

theorem bw_one (Y : List Nat) (hY : Y ≠ []) : bw (1 :: Y) = 1 + bw Y := by
  match Y, hY with
  | y :: V, _ => simp [bw_cons]

theorem bw_three (Y : List Nat) (hY : Y ≠ []) : bw (3 :: Y) = 2 + bw Y := by
  match Y, hY with
  | y :: V, _ => simp [bw_cons]

theorem bw_five (Y : List Nat) (hY : Y ≠ []) : bw (5 :: Y) = 3 + bw Y := by
  match Y, hY with
  | y :: V, _ => simp [bw_cons]

/-- Ones in front of a word: `wn (1^m X) + 1 = 2^m (wn X + 1)`. -/
theorem wn_ones (m : Nat) (X : List Nat) (hX : X ≠ []) :
    wn (List.replicate m 1 ++ X) + 1 = 2 ^ m * (wn X + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, wn_one _ (by simp [hX]), Nat.pow_succ]
    have e : 2 ^ m * 2 * (wn X + 1) = 2 * (2 ^ m * (wn X + 1)) := by
      rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
    rw [e]; omega

theorem bw_ones (m : Nat) (X : List Nat) (hX : X ≠ []) :
    bw (List.replicate m 1 ++ X) = m + bw X := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, bw_one _ (by simp [hX]), ih]; omega

/-- Two more in the last block doubles the number (the first block may be the last one). -/
theorem wn_add2 (y : Nat) (V : List Nat) (hy : V ≠ [] → 1 ≤ y) : wn ((y + 2) :: V) = 2 * wn (y :: V) := by
  match V, hy with
  | [], _ => rfl
  | z :: V', hy =>
    have := hy (by simp)
    simp only [wn_cons]
    have e1 : (y + 2 + 1) / 2 = (y + 1) / 2 + 1 := by omega
    have e2 : (y + 2 - 1) / 2 = (y - 1) / 2 + 1 := by omega
    rw [e1, e2, Nat.pow_succ, Nat.pow_succ]
    generalize 2 ^ ((y + 1) / 2) = P
    generalize 2 ^ ((y - 1) / 2) = Q
    generalize wn (z :: V') = w
    grind

theorem bw_add2 (y : Nat) (V : List Nat) (hy : V = [] → 2 ≤ y) : bw ((y + 2) :: V) = bw (y :: V) + 1 := by
  match V, hy with
  | [], hy => have := hy rfl; simp [bw]; omega
  | z :: V', _ => simp only [bw_cons]; omega

/-- `phi` lowers the number by one. -/
theorem wn_phi {W : List Nat} (h : goodW W) (h2 : 2 ≤ W.length) : wn (phi W) + 1 = wn W := by
  match W, h, h2 with
  | b :: y :: V, h, _ =>
    have hb : b % 2 = 1 := h.1
    have hy : 1 ≤ y := goodW_pos h.2
    have hy2 : V = [] → 2 ≤ y := by
      intro hV; subst hV; exact h.2.2
    simp only [phi]
    rw [wn_ones _ _ (by simp), wn_add2 y V (fun _ => hy), wn_cons]
    have e1 : (b + 1) / 2 = (b - 1) / 2 + 1 := by omega
    rw [e1, Nat.pow_succ]
    generalize 2 ^ ((b - 1) / 2) = P
    generalize wn (y :: V) = w
    grind

theorem bw_phi {W : List Nat} (h : goodW W) (h2 : 2 ≤ W.length) : bw (phi W) = bw W := by
  match W, h, h2 with
  | b :: y :: V, h, _ =>
    have hb : b % 2 = 1 := h.1
    have hy2 : V = [] → 2 ≤ y := by
      intro hV; subst hV; exact h.2.2
    simp only [phi]
    rw [bw_ones _ _ (by simp), bw_add2 y V hy2, bw_cons]; omega

/-- A valid word lasts fewer than `2 ^ bw W` steps of `phi`. -/
theorem wn_lt {W : List Nat} (h : goodW W) : wn W + 1 ≤ 2 ^ bw W := by
  match W, h with
  | [x], _ => simp [wn, bw]; exact Nat.one_le_two_pow
  | x :: y :: V, h =>
    have hx : x % 2 = 1 := h.1
    have ih := wn_lt h.2
    rw [wn_cons, bw_cons, Nat.pow_add]
    have e1 : (x + 1) / 2 = (x - 1) / 2 + 1 := by omega
    rw [e1]
    have hp := Nat.two_pow_pos ((x - 1) / 2)
    have hq : 2 ^ ((x - 1) / 2 + 1) = 2 * 2 ^ ((x - 1) / 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 := Nat.mul_le_mul_left (2 ^ ((x - 1) / 2 + 1)) ih
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega

/-- A word with at least two blocks lasts at least one step. -/
theorem wn_pos {W : List Nat} (h : 2 ≤ W.length) : 1 ≤ wn W := by
  match W, h with
  | x :: y :: V, _ => rw [wn_cons]; have := Nat.two_pow_pos ((x - 1) / 2); omega

theorem wn_single (x : Nat) : wn [x] = 0 := rfl

/-- `phi` twice, for a word that is not used up. -/
theorem wn_phi2 {W : List Nat} (h : goodW W) (hw : 2 ≤ wn W) :
    wn (phi (phi W)) + 2 = wn W ∧ bw (phi (phi W)) = bw W ∧ goodW (phi (phi W)) := by
  have hl : 2 ≤ W.length := by
    match W, hw with
    | [x], hw => simp [wn] at hw
    | [], hw => simp [wn] at hw
    | _ :: _ :: _, _ => simp
  have e1 := wn_phi h hl
  have h1 := goodW_phi h
  have hl1 : 2 ≤ (phi W).length := by
    match hpw : phi W, h1 with
    | [x], _ => have : wn (phi W) = 0 := by rw [hpw]; rfl
                omega
    | [], h1 => exact absurd h1 (by simp [goodW])
    | _ :: _ :: _, _ => simp
  have e2 := wn_phi h1 hl1
  exact ⟨by omega, by rw [bw_phi h1 hl1, bw_phi h hl], goodW_phi h1⟩

/-! ## The counter -/

/-- The counter's bit count: every gap counts `(g + 1) / 3` bits. -/
def psum : List Nat → Nat
  | [] => 0
  | g :: G => (g + 1) / 3 + psum G

/-- The counter's value below its first misaligned gap: bit `a - 1` and one bit after each aligned gap. -/
def lowv : Nat → List Nat → Nat
  | a, [] => 2 ^ (a - 1)
  | a, g :: G => if g % 3 = 2 then 2 ^ (a - 1) + lowv (a + (g + 1) / 3) G else 2 ^ (a - 1)

/-- The length the low counter has when it reaches the first misaligned gap (or the end). -/
def knext : Nat → List Nat → Nat
  | a, [] => a
  | a, g :: G => if g % 3 = 2 then knext (a + (g + 1) / 3) G else a + g / 3

/-- The residue mod 3 of the first misaligned gap, if there is one. -/
def mres : List Nat → Option Nat
  | [] => none
  | g :: G => if g % 3 = 2 then mres G else some (g % 3)

theorem two_pow_pred {a : Nat} (ha : 1 ≤ a) : 2 ^ (a - 1) + 2 ^ (a - 1) = 2 ^ a := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  simp [Nat.pow_succ]; omega

theorem pow_le {m n : Nat} (h : m ≤ n) : 2 ^ m ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) h

theorem psum_append (A B : List Nat) : psum (A ++ B) = psum A + psum B := by
  induction A with
  | nil => simp [psum]
  | cons g A ih => simp [psum, ih]; omega

theorem psum_rep (n g : Nat) : psum (List.replicate n g) = n * ((g + 1) / 3) := by
  induction n with
  | zero => simp [psum]
  | succ n ih => simp [List.replicate_succ, psum, ih, Nat.succ_mul]; omega

/-- The value bound: the low counter is below `2 ^ knext`. -/
theorem lowv_lt : ∀ (G : List Nat) (a : Nat), 1 ≤ a → lowv a G + 2 ^ (a - 1) ≤ 2 ^ knext a G
  | [], a, ha => by simp [lowv, knext]; rw [two_pow_pred ha]; exact Nat.le_refl _
  | g :: G, a, ha => by
    simp only [lowv, knext]
    split
    · rename_i hg
      have hp : 1 ≤ (g + 1) / 3 := by omega
      have ih := lowv_lt G (a + (g + 1) / 3) (by omega)
      have h1 := pow_le (show a ≤ a + (g + 1) / 3 - 1 by omega)
      have h2 := two_pow_pred ha
      omega
    · rw [two_pow_pred ha]; exact pow_le (by omega)

theorem knext_le : ∀ (G : List Nat) (a : Nat), knext a G ≤ a + psum G
  | [], a => by simp [knext, psum]
  | g :: G, a => by
    simp only [knext, psum]
    split
    · have := knext_le G (a + (g + 1) / 3); omega
    · have := psum G; omega

theorem mres_none : ∀ G : List Nat, mres G = none ↔ nmis G = 0
  | [] => by simp [mres, nmis]
  | g :: G => by
    simp only [mres, nmis]
    split
    · rename_i hg; rw [mres_none G]; simp [al, hg]
    · rename_i hg; simp [al, hg]

theorem knext_aligned : ∀ (G : List Nat) (a : Nat), mres G = none → knext a G = a + psum G
  | [], a, _ => by simp [knext, psum]
  | g :: G, a, h => by
    simp only [mres] at h
    simp only [knext, psum]
    split at h
    · rename_i hg; rw [if_pos hg, knext_aligned G _ h]; omega
    · cases h

/-- The top bit of an aligned counter. -/
theorem lowv_top : ∀ (G : List Nat) (a : Nat), 1 ≤ a → mres G = none → 2 ^ (a + psum G - 1) ≤ lowv a G
  | [], a, _, _ => by simp [lowv, psum]
  | g :: G, a, ha, h => by
    simp only [mres] at h
    simp only [lowv, psum]
    split at h
    · rename_i hg; rw [if_pos hg]
      have := lowv_top G (a + (g + 1) / 3) (by omega) h
      have e : a + ((g + 1) / 3 + psum G) - 1 = a + (g + 1) / 3 + psum G - 1 := by omega
      rw [e]; exact Nat.le_trans this (Nat.le_add_left _ _)
    · cases h

/-- An aligned nonempty gap list has at least one bit. -/
theorem psum_pos_aligned : ∀ (G : List Nat), mres G = none → G ≠ [] → 1 ≤ psum G
  | g :: G, h, _ => by
    simp only [mres] at h
    split at h
    · simp only [psum]; omega
    · cases h

/-- A run of gaps of 2 in front. -/
theorem lowv_rep2 : ∀ (t a : Nat) (X : List Nat), 1 ≤ a →
    lowv a (List.replicate t 2 ++ X) + 2 ^ (a - 1) = 2 ^ (a - 1 + t) + lowv (a + t) X
  | 0, a, X, _ => by simp; omega
  | t + 1, a, X, ha => by
    rw [List.replicate_succ, List.cons_append]
    simp only [lowv, show 2 % 3 = 2 by decide, if_true, show (2 + 1) / 3 = 1 by decide]
    have ih := lowv_rep2 t (a + 1) X (by omega)
    have e1 : a + 1 - 1 + t = a - 1 + (t + 1) := by omega
    have e2 : a + 1 + t = a + (t + 1) := by omega
    rw [e1, e2] at ih
    have := two_pow_pred ha
    have e3 : a + 1 - 1 = a := by omega
    rw [e3] at ih
    omega

theorem knext_rep2 : ∀ (t a : Nat) (X : List Nat), knext a (List.replicate t 2 ++ X) = knext (a + t) X
  | 0, a, X => by simp
  | t + 1, a, X => by
    rw [List.replicate_succ, List.cons_append]
    simp only [knext, show 2 % 3 = 2 by decide, if_true, show (2 + 1) / 3 = 1 by decide]
    rw [knext_rep2 t (a + 1) X]; congr 1; omega

theorem mres_rep2 : ∀ (t : Nat) (X : List Nat), mres (List.replicate t 2 ++ X) = mres X
  | 0, X => by simp
  | t + 1, X => by
    rw [List.replicate_succ, List.cons_append]
    simp only [mres, show 2 % 3 = 2 by decide, if_true]; exact mres_rep2 t X

theorem psum_rep2 (t : Nat) (X : List Nat) : psum (List.replicate t 2 ++ X) = t + psum X := by
  rw [psum_append, psum_rep]; simp

theorem lowv_mis {g : Nat} (a : Nat) (G : List Nat) (hg : g % 3 ≠ 2) : lowv a (g :: G) = 2 ^ (a - 1) := by
  simp [lowv, hg]

theorem knext_mis {g : Nat} (a : Nat) (G : List Nat) (hg : g % 3 ≠ 2) : knext a (g :: G) = a + g / 3 := by
  simp [knext, hg]

theorem mres_mis {g : Nat} (G : List Nat) (hg : g % 3 ≠ 2) : mres (g :: G) = some (g % 3) := by
  simp [mres, hg]

/-- One step of the counter past a gap of at least 3: the value grows by `2 ^ (b - 1)` (with the run of 2s in
front, by one). -/
theorem lowv_sub3 {h : Nat} (b : Nat) (G : List Nat) (hb : 1 ≤ b) (h3 : 3 ≤ h) :
    lowv (b + 1) ((h - 3) :: G) = lowv b (h :: G) + 2 ^ (b - 1) ∧
    knext (b + 1) ((h - 3) :: G) = knext b (h :: G) ∧
    psum ((h - 3) :: G) + 1 = psum (h :: G) ∧ mres ((h - 3) :: G) = mres (h :: G) := by
  have hm : (h - 3) % 3 = h % 3 := by omega
  simp only [lowv, knext, psum, mres, hm]
  have e1 : b + 1 + (h - 3 + 1) / 3 = b + (h + 1) / 3 := by omega
  have e2 : b + 1 + (h - 3) / 3 = b + h / 3 := by omega
  have e3 : b + 1 - 1 = b := by omega
  rw [e1, e2, e3]
  have := two_pow_pred hb
  refine ⟨?_, ?_, by omega, trivial⟩
  · split <;> omega
  · split <;> rfl


def Jnum : Option Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | none, w, B, v, _, _ => w + 2 * v + 1 ≤ 2 ^ (B + 1)
  | some 0, w, B, v, K, kn => K ≤ B ∧ ((w + 2 * v = 2 ^ B + 1 ∧ kn + 1 ≤ B) ∨ 2 ^ (K + 1) + 2 ≤ w + 2 * v)
  | some (_ + 1), w, B, v, K, _ => K + 2 ≤ B ∧ 2 ^ (K + 1) + 1 ≤ w + 2 * v

theorem pow_succ2 (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega

theorem pow_succ4 (n : Nat) : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_succ, Nat.pow_succ]; omega

/-- Regular steps: the word number drops by 2, the counter value grows by 1. -/
theorem Jnum_reg {m : Option Nat} {w B v K kn w' B' v' K' kn' : Nat} (h : Jnum m w B v K kn) (hw : w' + 2 = w)
    (hB : B' = B) (hv : v' = v + 1) (hK : K' = K) (hkn : kn' = kn) : Jnum m w' B' v' K' kn' := by
  subst hv hB hK hkn
  match m, h with
  | none, h => simp only [Jnum] at h ⊢; omega
  | some 0, h => simp only [Jnum] at h ⊢; omega
  | some (_ + 1), h => simp only [Jnum] at h ⊢; omega

theorem Jnum_mis {r w B v K kn : Nat} (h : Jnum (some r) w B v K kn) (hv : v + 1 ≤ 2 ^ kn) (hk : kn ≤ K) :
    3 ≤ w := by
  have h1 := pow_le hk
  have h2 := pow_succ2 K
  match r, h with
  | 0, h =>
    simp only [Jnum] at h
    rcases h with ⟨_, ⟨h3, h4⟩ | h3⟩
    · have := pow_le (show kn + 1 ≤ B from h4); have := pow_succ2 kn; omega
    · omega
  | _ + 1, h => simp only [Jnum] at h; omega

theorem wn_ge2_of_wshape {W : List Nat} (h : goodW W) (hw : wshape W = true) : 2 ≤ wn W := by
  match W, h, hw with
  | b :: y :: V, h, hw =>
    simp only [wshape, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hw
    rw [wn_cons]
    rcases hw with ⟨_, hb⟩ | ⟨⟨rfl, _⟩, hV⟩
    · have := pow_le (show 1 ≤ (b - 1) / 2 by omega); simp at this; omega
    · cases V with
      | nil => simp at hV
      | cons z V =>
        have := wn_pos (W := y :: z :: V) (by simp)
        simp; omega

theorem lowv_lt1 (G : List Nat) {a : Nat} (ha : 1 ≤ a) : lowv a G + 1 ≤ 2 ^ knext a G := by
  have := lowv_lt G a ha; have := Nat.one_le_two_pow (n := a - 1); omega

theorem K_le {K c v : Nat} (hK : 1 ≤ K) (hv : 2 ^ (K - 1) ≤ v) (h : 2 * v + 1 ≤ 2 ^ (c + 1)) : K ≤ c := by
  have := two_pow_pred hK
  rcases Nat.lt_or_ge c K with h1 | h1
  · have := pow_le (show c + 1 ≤ K by omega); omega
  · exact h1

theorem N_anom1 {w B v K kn c a vo : Nat} (hw : w + 1 = 2 ^ c) (hB : B = c) (hv : v = 1) (hkn : kn = a)
    (haK : a ≤ K) (hK : 1 ≤ K) (hvo : 2 ^ (K - 1) ≤ vo) (hJ : 2 * vo + 1 ≤ 2 ^ (c + 1))
    (hnb : a + 1 ≤ K ∨ a ≠ c) : Jnum (some 0) w B v K kn := by
  subst hB hv hkn
  have hKc := K_le hK hvo hJ
  simp only [Jnum]
  exact ⟨hKc, Or.inl ⟨by omega, by omega⟩⟩

theorem N_anom2 {w B v K kn c vo Ko : Nat} (hw : w + 2 = 4 * 2 ^ c) (hB : B = c + 2) (hv : 1 ≤ v)
    (hK : K + 1 = Ko) (hKo : 1 ≤ Ko) (hvo : 2 ^ (Ko - 1) ≤ vo) (hJ : 2 * vo + 1 ≤ 2 ^ (c + 2)) :
    Jnum (some 1) w B v K kn := by
  subst hB
  have hKc := K_le hKo hvo hJ
  simp only [Jnum]
  have := pow_le (show K + 1 ≤ c + 1 by omega)
  have := pow_succ2 c
  have := Nat.one_le_two_pow (n := c)
  omega

theorem al_of_small {G : List Nat} {a w B : Nat} (ha : 1 ≤ a)
    (hn : Jnum (mres G) w B (lowv a G) (a + psum G) (knext a G)) (hw : w ≤ 2) : mres G = none := by
  cases e : mres G with
  | none => rfl
  | some r => rw [e] at hn; have := Jnum_mis hn (lowv_lt1 G ha) (knext_le G a); omega

theorem ones_grow (m : Nat) (X : List Nat) (hX : X ≠ []) :
    2 ^ m * (wn X + 1) = wn (List.replicate m 1 ++ X) + 1 ∧ bw (List.replicate m 1 ++ X) = m + bw X ∧
    List.replicate m 1 ++ X ≠ [] :=
  ⟨(wn_ones m X hX).symm, bw_ones m X hX, by simp [hX]⟩

theorem fresh_facts (c : Nat) : wn (List.replicate c 1 ++ [2]) + 1 = 2 ^ c ∧
    bw (List.replicate c 1 ++ [2]) = c ∧ List.replicate c 1 ++ [2] ≠ [] := by
  obtain ⟨h1, h2, h3⟩ := ones_grow c [2] (by simp)
  refine ⟨?_, ?_, h3⟩
  · rw [← h1]; simp [wn]
  · rw [h2]; simp [bw]




/-! ## The invariant -/

/-- The invariant of 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---. -/
def J (c : AC) : Prop := goodW c.W ∧ 1 ≤ c.a ∧ nmis c.G ≤ 1 ∧
  Jnum (mres c.G) (wn c.W) (bw c.W) (lowv c.a c.G) (c.a + psum c.G) (knext c.a c.G)

/-- The one configuration where `J` is not kept. -/
def bad (c : AC) : Prop := ∃ x, c.W = [x] ∧ c.G = [] ∧ 2 * c.a + 2 = x

/-- The bits that blocks put in front of a word add. -/
def Eb : List Nat → Nat
  | [] => 0
  | b :: C => (b + 1) / 2 + Eb C

/-- The same, counted from below. -/
def Em : List Nat → Nat
  | [] => 0
  | b :: C => (b - 1) / 2 + Em C

theorem wn_consL (b : Nat) {Y : List Nat} (hY : Y ≠ []) :
    wn (b :: Y) = 2 ^ ((b + 1) / 2) * wn Y + 2 ^ ((b - 1) / 2) := by
  match Y, hY with
  | y :: V, _ => rfl

theorem bw_consL (b : Nat) {Y : List Nat} (hY : Y ≠ []) : bw (b :: Y) = (b + 1) / 2 + bw Y := by
  match Y, hY with
  | y :: V, _ => rfl

/-- Blocks put in front of a word multiply its number. -/
theorem wn_app : ∀ (C : List Nat) {X : List Nat}, X ≠ [] →
    2 ^ Eb C * wn X ≤ wn (C ++ X) ∧ 2 ^ Em C * (wn X + 1) ≤ wn (C ++ X) + 1 ∧
    bw (C ++ X) = Eb C + bw X ∧ C ++ X ≠ []
  | [], X, hX => by simp [Eb, Em, hX]
  | b :: C, X, hX => by
    obtain ⟨h1, h2, h3, h4⟩ := wn_app C hX
    simp only [List.cons_append, Eb, Em]
    rw [wn_consL b h4, bw_consL b h4, h3, Nat.pow_add, Nat.pow_add]
    have hPQ : 2 ^ ((b - 1) / 2) ≤ 2 ^ ((b + 1) / 2) := pow_le (by omega)
    generalize 2 ^ ((b + 1) / 2) = P at hPQ ⊢
    generalize 2 ^ ((b - 1) / 2) = Q at hPQ ⊢
    generalize 2 ^ Eb C = A at h1 ⊢
    generalize 2 ^ Em C = M at h2 ⊢
    generalize wn X = u at h1 h2 ⊢
    generalize wn (C ++ X) = y at h1 h2 ⊢
    refine ⟨?_, ?_, by omega, by simp⟩
    · have h5 := Nat.mul_le_mul_left P h1
      rw [Nat.mul_assoc]; exact Nat.le_trans h5 (Nat.le_add_right _ _)
    · have h5 := Nat.mul_le_mul_left Q h2
      have h6 := Nat.mul_le_mul_right y hPQ
      rw [Nat.mul_assoc]
      rw [Nat.mul_add Q y 1, Nat.mul_one] at h5
      omega

theorem wn_app1 {C X : List Nat} (hC : C ≠ []) (hX : X ≠ []) : 2 ^ Eb C * wn X + 1 ≤ wn (C ++ X) := by
  match C, hC with
  | b :: C, _ =>
    obtain ⟨h1, -, -, h4⟩ := wn_app C hX
    simp only [List.cons_append, Eb]
    rw [wn_consL b h4, Nat.pow_add, Nat.mul_assoc]
    have := Nat.mul_le_mul_left (2 ^ ((b + 1) / 2)) h1
    have := Nat.one_le_two_pow (n := (b - 1) / 2)
    omega

/-- The bound `wn W < 2 ^ bw W` also for a word whose last block is even. -/

theorem N_L {r w B v K kn t : Nat} (h : Jnum (some r) w B v K kn) (hv : v + 1 = 2 ^ (t + 1))
    (hk : r = 0 → kn = t + 1) (hw : 3 ≤ w) : 2 ^ K ≤ 2 ^ (t + 2) * (w - 2) := by
  have hP := pow_succ2 t
  have hP4 := pow_succ4 t
  have hK2 := pow_succ2 K
  have tail : 2 ^ (K + 1) + 1 ≤ w + 2 * v → 2 ^ K ≤ 2 ^ (t + 2) * (w - 2) := by
    intro h1
    rcases Nat.lt_or_ge (t + 1) K with hKt | hKt
    · have := pow_le (show t + 2 ≤ K by omega)
      have := Nat.le_mul_of_pos_left (w - 2) (Nat.two_pow_pos (t + 2))
      omega
    · have := pow_le hKt
      have := Nat.mul_le_mul_left (2 ^ (t + 2)) (show 1 ≤ w - 2 by omega)
      omega
  match r, h with
  | 0, h =>
    simp only [Jnum] at h
    obtain ⟨hKB, ⟨h1, h2⟩ | h1⟩ := h
    · have hkn := hk rfl
      subst hkn
      have eB : 2 ^ B = 2 ^ (t + 2) * 2 ^ (B - (t + 2)) := by rw [← Nat.pow_add]; congr 1; omega
      have hKX : 2 ^ K ≤ 2 ^ B := pow_le hKB
      rw [eB] at hKX h1
      generalize hX : 2 ^ (B - (t + 2)) = X at hKX h1
      have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_two_pow
      generalize hPP : 2 ^ (t + 2) = P at hKX h1 hP4 ⊢
      obtain ⟨X', rfl⟩ : ∃ X', X = X' + 1 := ⟨X - 1, by omega⟩
      rw [Nat.mul_succ] at hKX h1
      have hw2 : w - 2 = P * X' + 1 := by omega
      rw [hw2]
      have := Nat.le_mul_of_pos_left X' (show 0 < P by omega)
      have := Nat.mul_le_mul_left P (show X' + 1 ≤ P * X' + 1 by omega)
      rw [Nat.mul_succ] at this
      omega
    · exact tail (by omega)
  | _ + 1, h =>
    simp only [Jnum] at h
    exact tail (by omega)

/-- After a step that appends blocks worth `E` bits to the word and leaves a counter of length `K'`: the word
dominates the counter. -/
theorem N_D {w K t E K' B B' w' : Nat} (hL : 2 ^ K ≤ 2 ^ (t + 2) * (w - 2)) (hw : 2 ^ E * (w - 2) + 1 ≤ w')
    (hK : K' + t + 3 ≤ E + K) (hKB : K ≤ B) (hB : E + B ≤ B') : K' + 2 ≤ B' ∧ 2 ^ (K' + 1) + 1 ≤ w' := by
  refine ⟨by omega, ?_⟩
  have h1 : 2 ^ (t + 2) * 2 ^ (K' + 1) ≤ 2 ^ (E + K) := by rw [← Nat.pow_add]; exact pow_le (by omega)
  have h2 : 2 ^ (E + K) ≤ 2 ^ (t + 2) * (2 ^ E * (w - 2)) := by
    rw [Nat.pow_add]
    calc 2 ^ E * 2 ^ K ≤ 2 ^ E * (2 ^ (t + 2) * (w - 2)) := Nat.mul_le_mul_left _ hL
      _ = 2 ^ (t + 2) * (2 ^ E * (w - 2)) := Nat.mul_left_comm _ _ _
  have h3 := Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (Nat.two_pow_pos _)
  omega

theorem lowv_pos (a : Nat) (G : List Nat) : 1 ≤ lowv a G := by
  cases G with
  | nil => simp only [lowv]; exact Nat.one_le_two_pow
  | cons g G => simp only [lowv]; split <;> have := Nat.one_le_two_pow (n := a - 1) <;> omega

/-- A configuration whose word dominates its counter satisfies `J`. -/
theorem J_of_D {W : List Nat} {a : Nat} {G : List Nat} (hW : goodW W) (ha : 1 ≤ a) (hG : nmis G ≤ 1)
    (hB : a + psum G + 2 ≤ bw W) (hw : 2 ^ (a + psum G + 1) + 1 ≤ wn W) : J ⟨W, a, G⟩ := by
  refine ⟨hW, ha, hG, ?_⟩
  simp only
  have hv1 := lowv_pos a G
  cases e : mres G with
  | none =>
    simp only [Jnum]
    have h1 := lowv_lt1 G ha
    rw [knext_aligned G a e] at h1
    have h2 := wn_lt hW
    have h3 := pow_le (show a + psum G + 1 ≤ bw W by omega)
    have := pow_succ2 (a + psum G)
    have := pow_succ2 (bw W)
    omega
  | some r =>
    match r with
    | 0 => simp only [Jnum]; omega
    | _ + 1 => simp only [Jnum]; omega

theorem wn_ended {W : List Nat} (h : goodW W) (he : ended W = true) : wn W ≤ 1 := by
  match W, h, he with
  | [x], _, _ => simp [wn]
  | [1, y], _, _ => simp [wn_cons, wn]
  | x :: y :: z :: V, h, he => simp [ended] at he

/-- `J` excludes a lost race. -/
theorem J_notlost {c : AC} (hJ : J c) : ¬ lost c := by
  obtain ⟨W, a, G⟩ := c
  obtain ⟨hW, ha, _, hn⟩ := hJ
  rintro ⟨he, hm⟩
  simp only at hW ha hn he hm
  have := wn_ended hW he
  cases e : mres G with
  | none => rw [mres_none] at e; omega
  | some r =>
    rw [e] at hn
    have := Jnum_mis hn (lowv_lt1 G ha) (knext_le G a)
    omega

theorem Eb_append (A B : List Nat) : Eb (A ++ B) = Eb A + Eb B := by
  induction A with
  | nil => simp [Eb]
  | cons b A ih => simp [Eb, ih]; omega

theorem KB_of_some {r w B v K kn : Nat} (h : Jnum (some r) w B v K kn) : K ≤ B := by
  match r, h with
  | 0, h => exact h.1
  | _ + 1, h => simp only [Jnum] at h; omega

/-- A collision from a configuration with a pending misaligned gap gives a configuration with `J`. -/
theorem J_coll {W' : List Nat} {a' : Nat} {G' : List Nat} {r w B v K kn t E : Nat}
    (h : Jnum (some r) w B v K kn) (hv : v + 1 = 2 ^ (t + 1)) (hk : r = 0 → kn = t + 1)
    (hvk : v + 1 ≤ 2 ^ kn) (hkK : kn ≤ K)
    (hW : goodW W') (ha : 1 ≤ a') (hG : nmis G' ≤ 1)
    (hw : 2 ^ E * (w - 2) + 1 ≤ wn W') (hB : E + B ≤ bw W') (hK : a' + psum G' + t + 3 ≤ E + K) :
    J ⟨W', a', G'⟩ := by
  have h3 := Jnum_mis h hvk hkK
  have hL := N_L h hv hk h3
  obtain ⟨d1, d2⟩ := N_D hL hw hK (KB_of_some h) hB
  exact J_of_D hW ha hG d1 d2

/-- The collisions: the blocks they append outweigh the new low part. -/
theorem coll_rows {s p g U : Nat} {C : List Nat} {a' d : Nat} (h : coll s p g U = some (C, a', d)) :
    g ≤ 1 ∧ 1 ≤ a' ∧ C ≠ [] ∧ d ≤ 2 ∧ a' + 1 ≤ Eb C + U := by
  unfold coll at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [Eb] <;> omega

theorem bump_facts {Y : List Nat} (h : goodW Y) :
    wn (bump Y) = 2 * wn Y ∧ bw (bump Y) = bw Y + 1 ∧ bump Y ≠ [] ∧ goodW (bump Y) := by
  match Y, h with
  | y :: V, h =>
    refine ⟨wn_add2 y V (fun hV => ?_), bw_add2 y V (fun hV => ?_), by simp [bump], goodW_bump h⟩
    · exact goodW_pos h
    · subst hV; exact h.2

/-- The anomaly `[1, x]` with a one-unit counter: the word `5 :: fresh x` dominates any aligned counter no longer
than the old one. -/
theorem J_anu5 {x a' : Nat} {G' : List Nat} (hx : x % 2 = 0 ∧ 2 ≤ x) (ha : 1 ≤ a') (hG : nmis G' = 0)
    (hK : a' + psum G' ≤ (x - 2) / 2 + 1) : J ⟨5 :: fresh x, a', G'⟩ := by
  obtain ⟨f1, f2, f3⟩ := fresh_facts ((x - 2) / 2)
  refine ⟨goodW_cons_odd (by decide) (goodW_fresh hx), ha, show nmis G' ≤ 1 by omega, ?_⟩
  simp only
  have hm : mres G' = none := (mres_none G').2 hG
  rw [hm, wn_five _ f3, bw_five _ f3, f2]
  simp only [Jnum]
  have lv := lowv_lt1 G' ha
  rw [knext_aligned G' a' hm] at lv
  have := pow_le hK
  generalize (x - 2) / 2 = c at f1 this ⊢
  have e1 : 2 ^ (3 + c + 1) = 16 * 2 ^ c := by
    rw [show 3 + c + 1 = c + 4 by omega, Nat.pow_add]; omega
  have e2 : 2 ^ (c + 1) = 2 * 2 ^ c := pow_succ2 c
  omega


theorem J_mk {W : List Nat} {a : Nat} {G : List Nat} (hW : goodW W) (ha : 1 ≤ a) (hG : nmis G ≤ 1)
    (hn : Jnum (mres G) (wn W) (bw W) (lowv a G) (a + psum G) (knext a G)) : J ⟨W, a, G⟩ := ⟨hW, ha, hG, hn⟩

/-! ## The steps -/

theorem J_astep (c c' : AC) (hJ : J c) (hb : ¬ bad c) (h : astep c = some c') : J c' := by
  obtain ⟨c2, e2, -, ha', hG'⟩ := inv_step c ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩ (J_notlost hJ)
  rw [h] at e2; cases e2
  obtain ⟨W, a, G⟩ := c
  obtain ⟨hW, ha, hG, hn⟩ := hJ
  simp only at hW ha hG hn
  unfold astep at h
  split at h
  · -- the anomaly `[x]`
    rename_i x hWx
    simp only at hWx; subst hWx
    by_cases hc : x % 2 = 0 ∧ 2 ≤ x ∧ 1 ≤ a
    · rw [ite_t hc] at h; cases h
      refine J_mk (goodW_fresh ⟨hc.1, hc.2.1⟩) ha' hG' ?_
      have hal := al_of_small ha hn (by simp [wn])
      rw [hal] at hn; simp only [Jnum, wn_single, bw] at hn
      have h3 : (3 * (a - 1)) % 3 ≠ 2 := by omega
      rw [mres_mis _ h3, lowv_mis _ _ h3, knext_mis _ _ h3, show (3 * (a - 1)) % 3 = 0 by omega]
      obtain ⟨f1, f2, _⟩ := fresh_facts ((x - 2) / 2)
      have eK : 1 + psum ((3 * (a - 1)) :: G) = a + psum G := by simp only [psum]; omega
      rw [eK]
      have hnb : a + 1 ≤ a + psum G ∨ a ≠ (x - 2) / 2 := by
        by_cases hG0 : G = []
        · right; intro e; apply hb; exact ⟨x, rfl, hG0, by simp only; omega⟩
        · left; have := psum_pos_aligned G hal hG0; omega
      exact N_anom1 f1 f2 (by simp) (by omega) (by omega) (by omega) (lowv_top G a ha hal) (by omega) hnb
    · rw [ite_f hc] at h; cases h
  · -- the anomaly `[1, x]`
    rename_i x hWx
    simp only at hWx; subst hWx
    by_cases hx : x % 2 = 0 ∧ 2 ≤ x
    · rw [ite_t hx] at h
      by_cases h2 : 2 ≤ a
      · rw [ite_t h2] at h; cases h
        obtain ⟨f1, f2, f3⟩ := fresh_facts ((x - 2) / 2)
        refine J_mk (goodW_cons_odd (by decide) (goodW_fresh hx)) ha' hG' ?_
        have e2 : wn [1, x] = 1 := by simp [wn_cons, wn]
        have hal := al_of_small ha hn (by omega)
        have hJ : 2 * lowv a G + 1 ≤ 2 ^ ((x - 2) / 2 + 2) := by
          have e : bw [1, x] + 1 = (x - 2) / 2 + 2 := by simp [bw_cons, bw]; omega
          rw [hal] at hn; simp only [Jnum] at hn; rw [e, e2] at hn; omega
        have h3 : (3 * (a - 2) + 1) % 3 ≠ 2 := by omega
        rw [mres_mis _ h3, lowv_mis _ _ h3, show (3 * (a - 2) + 1) % 3 = 1 by omega]
        have eK : 1 + psum ((3 * (a - 2) + 1) :: G) + 1 = a + psum G := by simp only [psum]; omega
        exact N_anom2 (c := (x - 2) / 2) (by rw [wn_three _ f3]; omega) (by rw [bw_three _ f3]; omega)
          (by simp) eK (by omega) (lowv_top G a ha hal) hJ
      · rw [ite_f h2] at h
        by_cases h1 : a = 1
        · rw [ite_t h1] at h
          subst h1
          have e2 : wn [1, x] = 1 := by simp [wn_cons, wn]
          have hal := al_of_small (Nat.le_refl 1) hn (by omega)
          have h0 : nmis G = 0 := (mres_none G).1 hal
          have hJ2 : 2 * lowv 1 G + 1 ≤ 2 ^ ((x - 2) / 2 + 1 + 1) := by
            have e : bw [1, x] = (x - 2) / 2 + 1 := by simp [bw_cons, bw]; omega
            rw [hal] at hn; simp only [Jnum] at hn; rw [e, e2] at hn; omega
          have hK1 := K_le (by omega) (lowv_top G 1 (Nat.le_refl 1) hal) hJ2
          have hsp := lead2_spec G
          split at h
          · rename_i e; cases h
            rw [e] at hsp; simp only [List.replicate_zero, List.nil_append] at hsp; subst hsp
            exact J_anu5 hx (Nat.le_refl 1) rfl (by simp only [psum] at hK1 ⊢; omega)
          · rename_i hh G0 e
            rw [e] at hsp; simp only [List.replicate_zero, List.nil_append] at hsp; subst hsp
            by_cases h3 : 3 ≤ hh
            · rw [ite_t h3] at h; cases h
              refine J_anu5 hx (Nat.le_refl 1) ?_ ?_
              · rw [nmis_sub3 h3]; exact h0
              · simp only [psum] at hK1 ⊢; omega
            · rw [ite_f h3] at h; cases h
          · rename_i t e; cases h
            rw [e] at hsp; simp only [List.append_nil] at hsp; subst hsp
            refine J_anu5 hx (by omega) rfl ?_
            rw [psum_rep] at hK1; simp only [psum]; simp at hK1; omega
          · rename_i t hh G0 e
            rw [e] at hsp; subst hsp
            by_cases h3 : 3 ≤ hh
            · rw [ite_t h3] at h; cases h
              refine J_anu5 hx (by omega) ?_ ?_
              · rw [nmis_sub3 h3]; rw [nmis_twos] at h0; exact h0
              · rw [psum_rep2] at hK1; simp only [psum] at hK1 ⊢; omega
            · rw [ite_f h3] at h; cases h
        · rw [ite_f h1] at h; cases h
    · rw [ite_f hx] at h; cases h
  · rename_i hne1 hne2
    by_cases hw : wshape W = true
    · rw [ite_t hw] at h
      have hWg := hW
      obtain ⟨p1, p2, p3⟩ := wn_phi2 hWg (wn_ge2_of_wshape hWg hw)
      by_cases h2 : 2 ≤ a
      · -- the wide step
        rw [ite_t h2] at h; cases h
        refine J_mk p3 ha' hG' ?_
        have hm : (3 * (a - 2) + 2) % 3 = 2 := by omega
        have e : 1 + (3 * (a - 2) + 2 + 1) / 3 = a := by omega
        simp only [mres, lowv, knext, psum, hm, if_true, e]
        exact Jnum_reg hn p1 p2 (by simp; omega) (by omega) rfl
      · rw [ite_f h2] at h
        by_cases h1 : a = 1
        · rw [ite_t h1] at h
          subst h1
          have hsp := lead2_spec G
          split at h
          · -- the unit step that ends the gaps
            rename_i t e
            cases h
            refine J_mk p3 ha' hG' ?_
            rw [p2]
            rw [e] at hsp; simp only [List.append_nil] at hsp
            have r1 := lowv_rep2 t 1 [] (by omega)
            have r3 := mres_rep2 t []
            simp only [List.append_nil, lowv, mres] at r1 r3
            rw [hsp, r3] at hn
            simp only [mres, lowv, Jnum] at hn ⊢
            have := pow_succ2 t
            simp at r1 ⊢
            omega
          · rename_i t hh G0 e
            have hsp' : G = List.replicate t 2 ++ hh :: G0 := by rw [e] at hsp; exact hsp
            have r1 := lowv_rep2 t 1 (hh :: G0) (by omega)
            have r2 := knext_rep2 t 1 (hh :: G0)
            have r3 := mres_rep2 t (hh :: G0)
            have r4 := psum_rep2 t (hh :: G0)
            simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add, Nat.add_comm 1 t] at r1 r2
            rw [hsp'] at hn hG
            by_cases h3 : 3 ≤ hh
            · -- the unit step
              rw [ite_t h3] at h; cases h
              refine J_mk p3 ha' hG' ?_
              obtain ⟨s1, s2, s3, s4⟩ := lowv_sub3 (G := G0) (t + 1) (by omega) h3
              simp only [Nat.add_sub_cancel] at s1
              rw [show t + 1 + 1 = t + 2 from rfl] at s1 s2
              rw [r3] at hn
              rw [s4]
              exact Jnum_reg hn p1 p2 (by omega) (by omega) (by rw [s2, r2])
            · rw [ite_f h3] at h
              by_cases hh1 : hh ≤ 1
              · rw [ite_t hh1] at h
                have hsp0 := lead2_spec G0
                obtain ⟨b1, b2, b3, b4⟩ := bump_facts p3
                rw [lowv_mis _ _ (by omega), Nat.add_sub_cancel] at r1
                have hv : lowv 1 (List.replicate t 2 ++ hh :: G0) + 1 = 2 ^ (t + 1) := by
                  rw [pow_succ2]; omega
                have hm : mres (List.replicate t 2 ++ hh :: G0) = some hh := by
                  rw [r3, mres_mis _ (by omega)]; congr 1; omega
                have hk : knext 1 (List.replicate t 2 ++ hh :: G0) = t + 1 := by
                  rw [r2, knext_mis _ _ (by omega)]; omega
                rw [hm, hk] at hn
                split at h
                · rename_i C a2 d hc e3
                  cases h
                  dsimp only at ha' hG' ⊢
                  obtain ⟨hg0, ha1, hC0, hd, hE⟩ := coll_rows hc
                  have hgW := goodW_append (coll_spec hc).2 b4
                  have w1 := wn_app1 hC0 b3
                  obtain ⟨-, -, w3, -⟩ := wn_app C b3
                  rw [e3] at hsp0
                  generalize (lead2 G0).1 = U at hsp0 hc hE
                  simp only [List.append_nil] at hsp0
                  have q1 : psum G0 = U := by rw [hsp0, psum_rep]; simp
                  have hkK : t + 1 ≤ 1 + psum (List.replicate t 2 ++ hh :: G0) := by rw [r4]; omega
                  have hvk : lowv 1 (List.replicate t 2 ++ hh :: G0) + 1 ≤ 2 ^ (t + 1) := by omega
                  have hw' : 2 ^ (Eb C + 1) * (wn W - 2) + 1 ≤ wn (C ++ bump (phi (phi W))) := by
                    have e : wn (phi (phi W)) = wn W - 2 := by omega
                    rw [b1, e] at w1
                    rw [pow_succ2, Nat.mul_assoc, Nat.mul_left_comm]; exact w1
                  refine J_coll (t := t) (E := Eb C + 1) hn hv (fun _ => rfl) hvk hkK
                    hgW ha' hG' ?_ (by omega) ?_
                  · exact hw'
                  · rw [r4]; simp only [psum]; omega
                · rename_i C a2 d h' G' hc e3
                  by_cases h5 : 5 ≤ h'
                  · rw [ite_t h5] at h; cases h
                    dsimp only at ha' hG' ⊢
                    obtain ⟨hg0, ha1, hC0, hd, hE⟩ := coll_rows hc
                    have hgW := goodW_append (coll_spec hc).2 b4
                    have w1 := wn_app1 hC0 b3
                    obtain ⟨-, -, w3, -⟩ := wn_app C b3
                    rw [e3] at hsp0
                    generalize (lead2 G0).1 = U at hsp0 hc hE
                    have q1 : psum G0 = U + ((h' + 1) / 3 + psum G') := by rw [hsp0, psum_rep2]; rfl
                    have hkK : t + 1 ≤ 1 + psum (List.replicate t 2 ++ hh :: G0) := by rw [r4]; omega
                    have hvk : lowv 1 (List.replicate t 2 ++ hh :: G0) + 1 ≤ 2 ^ (t + 1) := by omega
                    have hw' : 2 ^ (Eb C + 1) * (wn W - 2) + 1 ≤ wn (C ++ bump (phi (phi W))) := by
                      have e : wn (phi (phi W)) = wn W - 2 := by omega
                      rw [b1, e] at w1
                      rw [pow_succ2, Nat.mul_assoc, Nat.mul_left_comm]; exact w1
                    refine J_coll (t := t) (E := Eb C + 1) hn hv (fun _ => rfl) hvk hkK
                      hgW ha' hG' ?_ (by omega) ?_
                    · exact hw'
                    · rw [r4]; simp only [psum]; omega
                  · rw [ite_f h5] at h; cases h
                · cases h
              · rw [ite_f hh1] at h; cases h
        · rw [ite_f h1] at h; cases h
    · rw [ite_f hw] at h; cases h


theorem J_start : J start := by
  refine ⟨⟨rfl, rfl, Nat.le_refl 2⟩, Nat.le_refl 1, Nat.zero_le 1, ?_⟩
  simp [start, mres, Jnum, wn_cons, wn, bw_cons, bw, lowv]

theorem J_orbit (c0 : AC) (hJ : J c0) :
    ∀ k, (∀ j c, arun j c0 = some c → ¬ bad c) → ∀ c, arun k c0 = some c → J c := by
  intro k
  induction k generalizing c0 with
  | zero => intro _ c h; simp only [arun, Option.some.injEq] at h; subst h; exact hJ
  | succ k ih =>
    intro hno c h
    simp only [arun] at h
    cases e : astep c0 with
    | none => rw [e] at h; cases h
    | some c1 =>
      rw [e, Option.bind_some] at h
      have hJ1 := J_astep c0 c1 hJ (hno 0 c0 rfl) e
      exact ih c1 hJ1 (fun j c' hr => hno (j + 1) c' (by simp only [arun, e, Option.bind_some]; exact hr)) c h

/-- **Halting needs the power-of-two coincidence.**  If the orbit of `astep` from the first Q configuration (step 27)
never reaches a one-block word `[2a+2]` with counter low part `a` and no gaps (counter value exactly
`2 ^ (bw W - 1)` at a one-block anomaly), the machine never halts from blank tape. -/
theorem not_halts_of_no_pow (h : ∀ k a, arun k start ≠ some ⟨[2 * a + 2], a, []⟩) : ¬ HaltsFromBlank := by
  have hno : ∀ j c, arun j start = some c → ¬ bad c := by
    rintro j ⟨W, a, G⟩ hr ⟨x, hW, hG, hx⟩
    simp only at hW hG hx
    subst hW hG hx
    exact h j a hr
  exact not_halts_of_races (fun k c hr => J_notlost (J_orbit start J_start k hno c hr))

end H67116

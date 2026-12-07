import XRace

/-!
# The race reduced to one counter value: 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RE---

`XRace.lean` proves that the machine halts only after a *lost race* (an anomaly while a misaligned gap is still
pending).  Here the race itself is analysed with two numbers:

* the word's number `wn W`: the number of `phi` steps the word lasts before it is a single block (`wn (phi W) + 1 =
  wn W`); a regular Q-step applies `phi` twice, so it lowers `wn` by 2;
* the counter's value `lowv a G`: the binary number whose set bits are the counter's low part and its aligned gaps
  up to the first misaligned gap; a regular Q-step adds 1 to it.

So `wn W + 2 * lowv a G` does not change between transients.  The bit counts `bw W` (the word's bits: `wn W <
2 ^ bw W`) and `a + psum G` (the counter's length, every gap counted as `(g + 1) / 3` bits) bound the two.  The
invariant `J` says, depending on the first misaligned gap:

* none (no cascade pending): `wn W + 2 v + 1 ≤ 2 ^ (bw W + 1)`, so at the next anomaly the counter is not longer
  than the word;
* a gap `= 0 (mod 3)` (a cascade that adds to the word): either the first collision of the epoch is still ahead
  and the word lasts until it (`wn W + 2 v = 2 ^ bw W + 1`, collision length `+ 1 ≤ bw W`), or the word already
  dominates the whole counter (`2 ^ (K + 1) + 2 ≤ wn W + 2 v`);
* a gap `= 1 (mod 3)` (a cascade that rebuilds the counter and leaves the word alone): the word outlasts the
  rebuilt counter (`2 ^ (K + 1) + 1 ≤ wn W + 2 v`, `K + 2 ≤ bw W`).

`J` holds at the start, and `bstep` keeps it at every step, except at one configuration: a one-block word `[2a+2]`
whose counter is its low part `a` alone, with no gaps (the counter value `2 ^ (bw W - 1)`).  Hence
`not_halts_of_no_pow`: if the orbit of `bstep` from step 27 never reaches such a configuration, the machine never
halts.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H98225

open TM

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
    · rw [mres_none G]; simp
    · simp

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


/-! ## The invariant -/

/-- The race condition on the numbers: the first misaligned gap's residue (if any), the word's number and bit count,
the counter's value, length and the position of its first misaligned gap. -/
def Jnum : Option Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | none, w, B, v, _, _ => w + 2 * v + 1 ≤ 2 ^ (B + 1)
  | some 0, w, B, v, K, kn => K ≤ B ∧ ((w + 2 * v = 2 ^ B + 1 ∧ kn + 1 ≤ B) ∨ 2 ^ (K + 1) + 2 ≤ w + 2 * v)
  | some (_ + 1), w, B, v, K, _ => K + 2 ≤ B ∧ 2 ^ (K + 1) + 1 ≤ w + 2 * v

/-- The invariant. -/
def J (c : AC) : Prop := goodW c.W ∧ 1 ≤ c.a ∧ nmis c.G ≤ 1 ∧
  Jnum (mres c.G) (wn c.W) (bw c.W) (lowv c.a c.G) (c.a + psum c.G) (knext c.a c.G)

/-- The one configuration where `J` is not kept: a one-block word `[2a+2]`, counter low part `a`, no gaps. -/
def bad (c : AC) : Prop := ∃ x, c.W = [x] ∧ c.G = [] ∧ 2 * c.a + 2 = x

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

/-- With a cascade pending, the word is not used up. -/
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

theorem wn_ended {W : List Nat} (h : goodW W) (he : ended W = true) : wn W ≤ 1 := by
  match W, h, he with
  | [x], _, _ => simp [wn]
  | x :: y :: V, h, he =>
    simp only [ended, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he
    rcases he with ⟨rfl, rfl⟩ | he
    · simp [wn_cons, wn]
    · have := h.1; omega

/-- The value of a misaligned counter is below `2 ^ knext`. -/
theorem lowv_lt1 (G : List Nat) {a : Nat} (ha : 1 ≤ a) : lowv a G + 1 ≤ 2 ^ knext a G := by
  have := lowv_lt G a ha; have := Nat.one_le_two_pow (n := a - 1); omega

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


/-! ## The rows of the collision and anomaly tables, in numbers -/

/-- The anomaly with a one-unit counter: the word becomes `3 :: fresh`, the leading 2s join the low part, and the
first longer gap (a 5 or a `3q+8`) loses 4. -/
theorem xanu_shape (c : Nat) (S : List Sg) {c' : AC} (h : xanu c S = some c') :
    c'.W = 3 :: (List.replicate c 1 ++ [2]) ∧ ∃ t R, flat S = List.replicate t 2 ++ R ∧ c'.a = t + 2 ∧
      ((R = [] ∧ c'.G = []) ∨ ∃ g R0, R = g :: R0 ∧ 5 ≤ g ∧ g % 3 = 2 ∧ c'.G = (g - 4) :: R0) := by
  unfold xanu at h
  split at h <;> cases h <;> refine ⟨by simp, ?_⟩
  · rename_i m0 k1 S
    exact ⟨m0 + 1, 5 :: (List.replicate k1 5 ++ flat S), by simp [flat, Sg.gs, List.replicate_succ], rfl,
      Or.inr ⟨5, _, rfl, by omega, rfl, by simp⟩⟩
  · rename_i m0 q1 S
    exact ⟨m0 + 1, (3 * q1 + 8) :: flat S, by simp [flat, Sg.gs], rfl,
      Or.inr ⟨_, _, rfl, by omega, by omega, by simp⟩⟩
  · rename_i m0
    exact ⟨m0 + 1, [], by simp [flat, Sg.gs], rfl, Or.inl ⟨rfl, rfl⟩⟩
  · rename_i k0 S
    exact ⟨0, 5 :: (List.replicate k0 5 ++ flat S), by simp [flat, Sg.gs, List.replicate_succ], rfl,
      Or.inr ⟨5, _, rfl, by omega, rfl, by simp⟩⟩
  · rename_i q0 S
    exact ⟨0, (3 * q0 + 8) :: flat S, by simp [flat, Sg.gs], rfl,
      Or.inr ⟨_, _, rfl, by omega, by omega, by simp⟩⟩
  · exact ⟨0, [], by simp [flat], rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- The collisions at a gap `= 1 (mod 3)`: nothing is added to the word; the 2s on both sides and the low part join
into the new low part, and the first longer gap loses 4. -/
theorem xcoll1_shape (s p : Nat) (S : List Sg) {C : List Nat} {a' : Nat} {G' : List Nat} {j : Nat}
    (h : xcoll s p 1 S = some (C, a', G', j)) :
    C = [] ∧ j = 0 ∧ ∃ U R, flat S = List.replicate U 2 ++ R ∧ a' = 2 * s + p + U + 3 ∧
      ((R = [] ∧ G' = []) ∨ ∃ g R0, R = g :: R0 ∧ 5 ≤ g ∧ g % 3 = 2 ∧ G' = (g - 4) :: R0) := by
  unfold xcoll at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    (try obtain ⟨rfl, rfl, rfl, rfl⟩ := h)
  all_goals try (exfalso; omega)
  all_goals refine ⟨rfl, rfl, ?_⟩
  · rename_i k0 S _
    exact ⟨0, 5 :: (List.replicate k0 5 ++ flat S), by simp [flat, Sg.gs, List.replicate_succ], by omega,
      Or.inr ⟨5, _, rfl, by omega, rfl, by simp⟩⟩
  · rename_i u k0 S _
    exact ⟨u + 1, 5 :: (List.replicate k0 5 ++ flat S), by simp [flat, Sg.gs, List.replicate_succ], by omega,
      Or.inr ⟨5, _, rfl, by omega, rfl, by simp⟩⟩
  · rename_i q0 S _
    exact ⟨0, (3 * q0 + 8) :: flat S, by simp [flat, Sg.gs], by omega, Or.inr ⟨_, _, rfl, by omega, by omega, by simp⟩⟩
  · rename_i u q0 S _
    exact ⟨u + 1, (3 * q0 + 8) :: flat S, by simp [flat, Sg.gs], by omega,
      Or.inr ⟨_, _, rfl, by omega, by omega, by simp⟩⟩
  · exact ⟨0, [], by simp [flat], by omega, Or.inl ⟨rfl, rfl⟩⟩
  · rename_i u _
    exact ⟨u + 1, [], by simp [flat, Sg.gs], by omega, Or.inl ⟨rfl, rfl⟩⟩
  · rename_i k0 S _
    exact ⟨0, 5 :: (List.replicate k0 5 ++ flat S), by simp [flat, Sg.gs, List.replicate_succ], by omega,
      Or.inr ⟨5, _, rfl, by omega, rfl, by simp⟩⟩
  · rename_i u k0 S _
    exact ⟨u + 1, 5 :: (List.replicate k0 5 ++ flat S), by simp [flat, Sg.gs, List.replicate_succ], by omega,
      Or.inr ⟨5, _, rfl, by omega, rfl, by simp⟩⟩
  · rename_i q0 S _
    exact ⟨0, (3 * q0 + 8) :: flat S, by simp [flat, Sg.gs], by omega, Or.inr ⟨_, _, rfl, by omega, by omega, by simp⟩⟩
  · rename_i u q0 S _
    exact ⟨u + 1, (3 * q0 + 8) :: flat S, by simp [flat, Sg.gs], by omega,
      Or.inr ⟨_, _, rfl, by omega, by omega, by simp⟩⟩
  · exact ⟨0, [], by simp [flat], by omega, Or.inl ⟨rfl, rfl⟩⟩
  · rename_i u _
    exact ⟨u + 1, [], by simp [flat, Sg.gs], by omega, Or.inl ⟨rfl, rfl⟩⟩


theorem ones_grow (m : Nat) (X : List Nat) (hX : X ≠ []) :
    2 ^ m * (wn X + 1) = wn (List.replicate m 1 ++ X) + 1 ∧ bw (List.replicate m 1 ++ X) = m + bw X ∧
    List.replicate m 1 ++ X ≠ [] :=
  ⟨(wn_ones m X hX).symm, bw_ones m X hX, by simp [hX]⟩

theorem le_pow_mul (m n : Nat) : n ≤ 2 ^ m * n := Nat.le_mul_of_pos_left n (Nat.two_pow_pos m)

/-- The collisions at a gap `= 0 (mod 3)`: the new low part is at most one more than the 2s after the gap, the next
gap is `= 0 (mod 3)` again only after a lone 0, and the blocks added at least quadruple the word's number. -/
theorem coll_shape {s p g U : Nat} {C : List Nat} {a' d : Nat} (h : coll s p g U = some (C, a', d)) :
    g = 0 ∧ 1 ≤ a' ∧ a' ≤ U + 1 ∧ ((p = 0 ∧ U = 0 ∧ d = 0) ∨ d = 1) ∧
    ∀ X : List Nat, X ≠ [] → 4 * (wn X + 1) ≤ wn (C ++ X) + 4 ∧ bw X + 2 ≤ bw (C ++ X) := by
  unfold coll at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
    refine ⟨rfl, by omega, by omega, by omega, fun X hX => ?_⟩
  all_goals first
    | (obtain ⟨h1, h2, h3⟩ := ones_grow (3 * s) X hX
       have := le_pow_mul (3 * s) (wn X + 1)
       simp only [ones, List.cons_append]
       first
         | (rw [wn_three _ h3, bw_three _ h3]; omega)
         | (rw [wn_five _ h3, bw_five _ h3]; omega))
    | (have e : (1 :: 1 :: 1 :: List.replicate (3 * s) 1) ++ X = List.replicate (3 * s + 3) 1 ++ X := by
         simp [List.replicate_succ]
       simp only [ones]
       rw [e]
       obtain ⟨h1, h2, h3⟩ := ones_grow (3 * s + 3) X hX
       have := le_pow_mul (3 * s) (wn X + 1)
       rw [Nat.pow_add] at h1
       have e8 : 2 ^ (3 * s) * 2 ^ 3 * (wn X + 1) = 8 * (2 ^ (3 * s) * (wn X + 1)) := by
         rw [Nat.mul_comm (2 ^ (3 * s)) (2 ^ 3), Nat.mul_assoc]
       omega)

theorem coll_total0 (s p U : Nat) (hp : p < 2) : ∃ r, coll s p 0 U = some r := by
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;>
  rcases U with _ | _ | u <;> simp [coll]


/-! ## The invariant across each kind of step, in numbers -/

/-- An aligned counter of length `K` fits in `c` bits when twice its value is below `2 ^ (c + 1)`. -/
theorem K_le {K c v : Nat} (hK : 1 ≤ K) (hv : 2 ^ (K - 1) ≤ v) (h : 2 * v + 1 ≤ 2 ^ (c + 1)) : K ≤ c := by
  have := two_pow_pred hK
  rcases Nat.lt_or_ge c K with h1 | h1
  · have := pow_le (show c + 1 ≤ K by omega); omega
  · exact h1

/-- The anomaly `[x]`: the fresh word lasts exactly until the first collision. -/
theorem N_anom1 {w B v K kn c a vo : Nat} (hw : w + 1 = 2 ^ c) (hB : B = c) (hv : v = 1) (hkn : kn = a)
    (haK : a ≤ K) (hK : 1 ≤ K) (hvo : 2 ^ (K - 1) ≤ vo) (hJ : 2 * vo + 1 ≤ 2 ^ (c + 1))
    (hnb : a + 1 ≤ K ∨ a ≠ c) : Jnum (some 0) w B v K kn := by
  subst hB hv hkn
  have hKc := K_le hK hvo hJ
  simp only [Jnum]
  exact ⟨hKc, Or.inl ⟨by omega, by omega⟩⟩

/-- The anomaly `[1, x]` (both rules): the word `3 :: fresh` outlasts the rebuilt counter. -/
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

/-- An epoch that ends with all gaps aligned: the word number and the counter both fit. -/
theorem N_al_end {w B v K kn : Nat} (hw : w + 1 ≤ 2 ^ B) (hv : 2 * v ≤ 2 ^ B) : Jnum none w B v K kn := by
  simp only [Jnum]; have := pow_succ2 B; omega

/-- Before a cascade at a gap `= 0 (mod 3)` that does not end the counter: the word's number bounds the rest of the
counter. -/
theorem N_c0_bound {w B v K t : Nat} (h : Jnum (some 0) w B v K (t + 1)) (hv : v + 1 = 2 ^ (t + 1))
    (hK : t + 3 ≤ K) : 2 ^ (K - t - 1) + 16 ≤ 8 * w ∧ K ≤ B := by
  simp only [Jnum] at h
  obtain ⟨hKB, h1 | h1⟩ := h
  · refine ⟨?_, hKB⟩
    obtain ⟨h1, h2⟩ := h1
    have hP := pow_succ2 t
    have hP4 := pow_succ4 t
    have eB : 2 ^ B = 2 ^ (t + 2) * 2 ^ (B - (t + 2)) := by rw [← Nat.pow_add]; congr 1; omega
    generalize hX : 2 ^ (B - (t + 2)) = X at eB
    have hX1 : 1 ≤ X := by rw [← hX]; exact Nat.one_le_two_pow
    have hXe : 2 ^ (K - t - 1) ≤ 2 * X := by
      rw [← hX, ← pow_succ2]; exact pow_le (by omega)
    generalize hPP : 2 ^ (t + 2) = P at eB hP
    obtain ⟨P', rfl⟩ : ∃ P', P = P' + 1 := ⟨P - 1, by omega⟩
    rw [Nat.succ_mul] at eB
    have := Nat.le_mul_of_pos_right P' hX1
    omega
  · refine ⟨?_, hKB⟩
    have := pow_le (show t + 2 ≤ K by omega)
    have := pow_le (show K - t - 1 ≤ K by omega)
    have := pow_succ2 t
    have := pow_succ4 t
    have := pow_succ2 K
    omega

/-- After a cascade at a gap `= 0 (mod 3)` that leaves a gap `= 0 (mod 3)`. -/
theorem N_c0_d0 {w B K t w' B' v' K' kn' : Nat} (hb : 2 ^ (K - t - 1) + 16 ≤ 8 * w) (hKB : K ≤ B)
    (hw : 8 * w ≤ w' + 16) (hB : B ≤ B') (hK : K' + t + 2 = K) (hv : v' = 1) :
    Jnum (some 0) w' B' v' K' kn' := by
  subst hv
  simp only [Jnum]
  have := pow_le (show K' + 1 ≤ K - t - 1 by omega)
  exact ⟨by omega, Or.inr (by omega)⟩

/-- After a cascade at a gap `= 0 (mod 3)` that leaves a gap `= 1 (mod 3)`. -/
theorem N_c0_d1 {w B K t w' B' v' K' kn' : Nat} (hb : 2 ^ (K - t - 1) + 16 ≤ 8 * w) (hKB : K ≤ B)
    (hw : 8 * w ≤ w' + 16) (hB : B ≤ B') (hK : K' + t + 2 ≤ K) (hv : 1 ≤ v') :
    Jnum (some 1) w' B' v' K' kn' := by
  simp only [Jnum]
  have := pow_le (show K' + 1 ≤ K - t - 1 by omega)
  omega

/-- A cascade at a gap `= 1 (mod 3)`: the word is untouched and the rebuilt low part is at least as large. -/
theorem N_x1 {w B v K kn t w' v' kn' : Nat} (h : Jnum (some 1) w B v K kn) (hv : v + 1 = 2 ^ (t + 1))
    (hw : w' + 2 = w) (hv' : 2 ^ (t + 2) ≤ 2 * v') : Jnum (some 1) w' B v' K kn' := by
  simp only [Jnum] at h ⊢
  have := pow_succ2 t
  have := pow_succ4 t
  omega


/-! ## The invariant is kept -/

theorem al_of_small {G : List Nat} {a w B : Nat} (ha : 1 ≤ a)
    (hn : Jnum (mres G) w B (lowv a G) (a + psum G) (knext a G)) (hw : w ≤ 2) : mres G = none := by
  cases e : mres G with
  | none => rfl
  | some r => rw [e] at hn; have := Jnum_mis hn (lowv_lt1 G ha) (knext_le G a); omega

theorem bump_facts {Y : List Nat} (h : goodW Y) :
    wn (bump Y) = 2 * wn Y ∧ bw (bump Y) = bw Y + 1 ∧ bump Y ≠ [] ∧ goodW (bump Y) := by
  match Y, h with
  | y :: V, h =>
    refine ⟨wn_add2 y V (fun hV => ?_), bw_add2 y V (fun hV => ?_), by simp [bump], goodW_bump h⟩
    · exact goodW_pos h
    · subst hV; exact h.2

theorem fresh_facts (c : Nat) : wn (List.replicate c 1 ++ [2]) + 1 = 2 ^ c ∧
    bw (List.replicate c 1 ++ [2]) = c ∧ List.replicate c 1 ++ [2] ≠ [] := by
  obtain ⟨h1, h2, h3⟩ := ones_grow c [2] (by simp)
  refine ⟨?_, ?_, h3⟩
  · rw [← h1]; simp [wn]
  · rw [h2]; simp [bw]

theorem J_astep (c c' : AC) (hJ : J c) (hb : ¬ bad c) (h : astep c = some c') : J c' := by
  obtain ⟨_, ha', hG'⟩ := astep_inv c c' ⟨goodH_of_goodW hJ.1, hJ.2.1, hJ.2.2.1⟩ (J_notlost hJ) h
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
      refine ⟨goodW_fresh ⟨hc.1, hc.2.1⟩, ha', hG', ?_⟩
      dsimp only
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
        refine ⟨goodW_cons_odd (by decide) (goodW_fresh hx), ha', hG', ?_⟩
        dsimp only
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
      · rw [ite_f h2] at h; cases h
    · rw [ite_f hx] at h; cases h
  · rename_i hne1 hne2
    by_cases hw : wshape W = true
    · rw [ite_t hw] at h
      obtain ⟨p1, p2, p3⟩ := wn_phi2 hW (wn_ge2_of_wshape hW hw)
      by_cases h2 : 2 ≤ a
      · -- the wide step
        rw [ite_t h2] at h; cases h
        refine ⟨p3, ha', hG', ?_⟩
        dsimp only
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
            refine ⟨p3, ha', hG', ?_⟩
            dsimp only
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
              refine ⟨p3, ha', hG', ?_⟩
              dsimp only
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
                have h00 : nmis G0 = 0 := by
                  rw [nmis_twos] at hG; exact nmis_le_of_cons (g := hh) hG (by omega)
                obtain ⟨b1, b2, b3, b4⟩ := bump_facts p3
                split at h
                · -- the cascade ends the gaps
                  rename_i C a2 d hc e3
                  cases h
                  obtain ⟨hg0, ha1, ha2, hd, hwc⟩ := coll_shape hc
                  subst hg0
                  obtain ⟨w1, w2⟩ := hwc _ b3
                  have hgW := goodW_append (coll_spec hc).2 b4
                  refine ⟨hgW, ha', hG', ?_⟩
                  dsimp only
                  rw [e3] at hsp0
                  generalize (lead2 G0).1 = U at hsp0 hc ha2
                  simp only [List.append_nil] at hsp0
                  have q1 : psum G0 = U := by rw [hsp0, psum_rep]; simp
                  have hm : mres (List.replicate t 2 ++ 0 :: G0) = some 0 := by rw [r3]; rfl
                  rw [hm] at hn
                  have hKB : 1 + psum (List.replicate t 2 ++ 0 :: G0) ≤ bw W := by
                    simp only [Jnum] at hn; exact hn.1
                  rw [r4] at hKB; simp only [psum] at hKB
                  simp only [mres, lowv, knext, psum]
                  apply N_al_end (wn_lt hgW)
                  have := two_pow_pred ha1
                  have := pow_le (show a2 ≤ bw (C ++ bump (phi (phi W))) by omega)
                  omega
                · rename_i C a2 d h' G' hc e3
                  by_cases h5 : 5 ≤ h'
                  · rw [ite_t h5] at h; cases h
                    obtain ⟨hg0, ha1, ha2, hd, hwc⟩ := coll_shape hc
                    subst hg0
                    obtain ⟨w1, w2⟩ := hwc _ b3
                    have hgW := goodW_append (coll_spec hc).2 b4
                    refine ⟨hgW, ha', hG', ?_⟩
                    dsimp only
                    rw [e3] at hsp0
                    generalize (lead2 G0).1 = U at hsp0 hc ha2 hd
                    have hh2 : h' % 3 = 2 := by
                      rw [hsp0, nmis_twos] at h00; simp only [nmis] at h00; split at h00 <;> omega
                    have q1 : psum G0 = U + ((h' + 1) / 3 + psum G') := by rw [hsp0, psum_rep2]; rfl
                    have hm : mres (List.replicate t 2 ++ 0 :: G0) = some 0 := by rw [r3]; rfl
                    have hk : knext 1 (List.replicate t 2 ++ 0 :: G0) = t + 1 := by
                      rw [r2, knext_mis _ _ (by decide)]
                    have hv : lowv 1 (List.replicate t 2 ++ 0 :: G0) + 1 = 2 ^ (t + 1) := by
                      rw [lowv_mis _ _ (by decide), Nat.add_sub_cancel] at r1; rw [pow_succ2]; omega
                    rw [hm, hk] at hn
                    have hK : 1 + psum (List.replicate t 2 ++ 0 :: G0) = 1 + t + U + (h' + 1) / 3 + psum G' := by
                      rw [r4]; simp only [psum]; omega
                    rw [hK] at hn
                    obtain ⟨bnd, hKB⟩ := N_c0_bound hn hv (by omega)
                    have hw8 : 8 * wn W ≤ wn (C ++ bump (phi (phi W))) + 16 := by omega
                    have hBB : bw W ≤ bw (C ++ bump (phi (phi W))) := by omega
                    rcases hd with ⟨_, hU0, rfl⟩ | rfl
                    · have hx : (h' - 5 + 0) % 3 ≠ 2 := by omega
                      rw [mres_mis _ hx, lowv_mis _ _ hx, show (h' - 5 + 0) % 3 = 0 by omega]
                      exact N_c0_d0 bnd hKB hw8 hBB (by simp only [psum]; omega)
                        (by rw [show a2 = 1 by omega])
                    · have hx : (h' - 5 + 1) % 3 ≠ 2 := by omega
                      rw [mres_mis _ hx, lowv_mis _ _ hx, show (h' - 5 + 1) % 3 = 1 by omega]
                      exact N_c0_d1 bnd hKB hw8 hBB (by simp only [psum]; omega) Nat.one_le_two_pow
                  · rw [ite_f h5] at h; cases h
                · cases h
              · rw [ite_f hh1] at h; cases h
        · rw [ite_f h1] at h; cases h
    · rw [ite_f hw] at h; cases h


theorem addh_zero : ∀ W : List Nat, addh 0 W = W
  | [] => rfl
  | _ :: _ => rfl

theorem J_xstep (c c' : AC) (hJ : J c) (hn : astep c = none) (h : xstep c = some c') : J c' := by
  obtain ⟨c2, e2, _, ha', hG'⟩ := xstep_inv c ⟨goodH_of_goodW hJ.1, hJ.2.1, hJ.2.2.1⟩ (J_notlost hJ) hn
  rw [h] at e2; cases e2
  obtain ⟨W', a', G'⟩ := c'
  simp only at ha' hG'
  obtain ⟨W, a, G⟩ := c
  obtain ⟨hW, ha, hG, hJn⟩ := hJ
  simp only at hW ha hG hJn
  unfold astep at hn
  split at hn
  · rename_i x hWx
    simp only at hWx; subst hWx
    rw [ite_t ⟨hW.1, hW.2, ha⟩] at hn; cases hn
  · -- the anomaly with a one-unit counter
    rename_i y hWx
    simp only at hWx; subst hWx
    have hy : y % 2 = 0 ∧ 2 ≤ y := hW.2
    rw [ite_t hy] at hn
    have ha1 : a = 1 := by
      rcases Nat.lt_or_ge a 2 with h' | h'
      · omega
      · rw [ite_t h'] at hn; cases hn
    subst ha1
    simp only [xstep, hy.1, hy.2, and_self, ite_true, if_true, true_and, and_true] at h
    obtain ⟨hW', t, R, hf, ha2, hR⟩ := xanu_shape _ _ h
    simp only at hW' ha2 hR
    rw [flat_rl] at hf
    subst hW' ha2
    obtain ⟨f1, f2, f3⟩ := fresh_facts ((y - 2) / 2)
    refine ⟨goodW_cons_odd (by decide) (goodW_fresh hy), ha', hG', ?_⟩
    simp only
    have e2 : wn [1, y] = 1 := by simp [wn_cons, wn]
    have hal := al_of_small (Nat.le_refl 1) hJn (by omega)
    have hJ : 2 * lowv 1 G + 2 ≤ 2 ^ ((y - 2) / 2 + 2) := by
      have e : bw [1, y] + 1 = (y - 2) / 2 + 2 := by simp [bw_cons, bw]; omega
      rw [hal] at hJn; simp only [Jnum] at hJn; rw [e, e2] at hJn; omega
    have r1 := lowv_rep2 t 1 R (by omega)
    simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add, Nat.add_comm 1 t] at r1
    rw [← hf] at r1
    have hw' := wn_three _ f3
    have hb' := bw_three _ f3
    rcases hR with ⟨rfl, rfl⟩ | ⟨g, R0, rfl, hg5, hg2, rfl⟩
    · simp only [mres]
      simp only [lowv, List.append_nil, Nat.add_sub_cancel] at r1 ⊢
      rw [pow_succ4] at hJ
      apply N_al_end (by rw [hw', hb', f2, Nat.add_comm 2, pow_succ4]; omega)
      rw [hb', f2, Nat.add_comm 2, pow_succ4, show t + 2 - 1 = t + 1 by omega]
      have := pow_succ2 t
      omega
    · have hx : (g - 4) % 3 ≠ 2 := by omega
      rw [mres_mis _ hx, lowv_mis _ _ hx, show (g - 4) % 3 = 1 by omega]
      have eK : t + 2 + psum ((g - 4) :: R0) + 1 = 1 + psum G := by
        rw [hf, psum_rep2]; simp only [psum]; omega
      exact N_anom2 (c := (y - 2) / 2) (by rw [hw']; omega) (by rw [hb']; omega) Nat.one_le_two_pow eK
        (by omega) (lowv_top G 1 (Nat.le_refl 1) hal) (by omega)
  · rename_i hne1 hne2
    rcases W with _ | ⟨x, _ | ⟨y, V⟩⟩
    · exact absurd hW id
    · exact absurd rfl (hne1 x)
    have h1 : ¬ (x = 1 ∧ V = []) := by rintro ⟨rfl, rfl⟩; exact hne2 y rfl
    have hx : x % 2 = 1 := hW.1
    have hx2 : ¬ (x % 2 = 0 ∧ 2 ≤ x ∧ 1 ≤ y ∧ 1 ≤ a) := fun h => by omega
    have hw := wshape_of_goodW hW (fun z e => by simp at e) (fun z e => by
      simp only [List.cons.injEq] at e; exact h1 ⟨e.1, e.2.2⟩)
    rw [ite_t hw] at hn
    have ha1 : a = 1 := by
      rcases Nat.lt_or_ge a 2 with h' | h'
      · omega
      · rw [ite_t h'] at hn; cases hn
    subst ha1
    rw [ite_f (by omega : ¬ 2 ≤ 1), ite_t rfl] at hn
    simp only [xstep] at h
    rw [ite_f h1, ite_f hx2, ite_t ⟨hw, trivial⟩] at h
    obtain ⟨p1, p2, p3⟩ := wn_phi2 hW (wn_ge2_of_wshape hW hw)
    have hsp := lead2_spec G
    cases e : lead2 G with
    | mk t R =>
      rw [e] at hn h hsp
      cases R with
      | nil => simp at hn
      | cons hh G0 =>
        simp only at hn h hsp
        have hne := lead2_head G hh G0 (by rw [e])
        have hh1 : hh ≤ 1 := by
          rcases Nat.lt_or_ge hh 3 with h3 | h3
          · omega
          · rw [ite_t h3] at hn; cases hn
        rw [ite_t hh1] at h
        rw [ite_f (by omega : ¬ 3 ≤ hh), ite_t hh1] at hn
        rw [hsp] at hG hJn
        have h00 : nmis G0 = 0 := by
          rw [nmis_twos] at hG; exact nmis_le_of_cons (g := hh) hG (by omega)
        have r1 := lowv_rep2 t 1 (hh :: G0) (by omega)
        have r3 := mres_rep2 t (hh :: G0)
        have r4 := psum_rep2 t (hh :: G0)
        simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add, Nat.add_comm 1 t] at r1
        rw [lowv_mis _ _ (by omega), Nat.add_sub_cancel] at r1
        cases ex : xcoll (t / 2) (t % 2) hh (rl G0) with
        | none => rw [ex] at h; cases h
        | some r =>
          obtain ⟨C, a2, G2, j⟩ := r
          rw [ex] at h; cases h
          rcases (show hh = 0 ∨ hh = 1 by omega) with rfl | rfl
          · -- a cascade at a gap 0 is a step of `astep`
            exfalso
            have hsp0 := lead2_spec G0
            obtain ⟨r, er⟩ := coll_total0 (t / 2) (t % 2) (lead2 G0).1 (Nat.mod_lt _ (by decide))
            obtain ⟨C', a3, d⟩ := r
            rw [er] at hn
            cases e0 : (lead2 G0).2 with
            | nil => rw [e0] at hn; simp at hn
            | cons h' G'' =>
              rw [e0] at hn hsp0
              have hne' := lead2_head G0 h' G'' e0
              have : h' % 3 = 2 := by
                rw [hsp0, nmis_twos] at h00; simp only [nmis] at h00; split at h00 <;> omega
              simp only at hn
              rw [ite_t (by omega : 5 ≤ h')] at hn; cases hn
          · -- a cascade at a gap 1
            obtain ⟨rfl, rfl, U, R, hf, ha2, hR⟩ := xcoll1_shape _ _ _ ex
            rw [flat_rl] at hf
            simp only [List.nil_append, addh_zero] at ha' hG' ⊢
            refine ⟨p3, ha', hG', ?_⟩
            dsimp only
            have hm : mres (List.replicate t 2 ++ 1 :: G0) = some 1 := by rw [r3]; rfl
            rw [hm] at hJn
            have hv : lowv 1 (List.replicate t 2 ++ 1 :: G0) + 1 = 2 ^ (t + 1) := by rw [pow_succ2]; omega
            have hJ1 := hJn
            simp only [Jnum] at hJ1
            have hK : 1 + psum (List.replicate t 2 ++ 1 :: G0) = 1 + t + U + psum R := by
              rw [r4, hf]; simp only [psum, psum_rep2]; omega
            rcases hR with ⟨rfl, rfl⟩ | ⟨g, R0, rfl, hg5, hg2, rfl⟩
            · simp only [mres, lowv]
              apply N_al_end (wn_lt p3)
              simp only [psum] at hK
              have := two_pow_pred (show 1 ≤ a' by omega)
              have := pow_le (show a' ≤ bw (phi (phi (x :: y :: V))) by omega)
              omega
            · have hx : (g - 4) % 3 ≠ 2 := by omega
              rw [mres_mis _ hx, lowv_mis _ _ hx, show (g - 4) % 3 = 1 by omega, p2]
              have eK : a' + psum ((g - 4) :: R0) = 1 + psum (List.replicate t 2 ++ 1 :: G0) := by
                rw [hK]; simp only [psum]; omega
              rw [eK]
              have := two_pow_pred (show 1 ≤ a' by omega)
              have := pow_le (show t + 2 ≤ a' by omega)
              exact N_x1 hJn hv p1 (by omega)


/-- **`J` is kept** by every step of the map, except at the configuration `bad`. -/
theorem J_step (c c' : AC) (hJ : J c) (hb : ¬ bad c) (h : bstep c = some c') : J c' := by
  unfold bstep at h
  cases e : astep c with
  | some c1 => rw [e] at h; simp only [Option.some.injEq] at h; subst h; exact J_astep c _ hJ hb e
  | none => rw [e] at h; exact J_xstep c c' hJ e h

theorem J_start : J start := by
  refine ⟨⟨rfl, rfl, Nat.le_refl 2⟩, Nat.le_refl 1, Nat.zero_le 1, ?_⟩
  simp [start, mres, Jnum, wn_cons, wn, bw_cons, bw, lowv]

theorem J_orbit (c0 : AC) (hJ : J c0) :
    ∀ k, (∀ j c, brun j c0 = some c → ¬ bad c) → ∀ c, brun k c0 = some c → J c := by
  intro k
  induction k generalizing c0 with
  | zero => intro _ c h; simp only [brun, Option.some.injEq] at h; subst h; exact hJ
  | succ k ih =>
    intro hno c h
    simp only [brun] at h
    cases e : bstep c0 with
    | none => rw [e] at h; cases h
    | some c1 =>
      rw [e, Option.bind_some] at h
      have hJ1 := J_step c0 c1 hJ (hno 0 c0 rfl) e
      exact ih c1 hJ1 (fun j c' hr => hno (j + 1) c' (by simp only [brun, e, Option.bind_some]; exact hr)) c h

/-- **Halting needs the power-of-two coincidence.**  If the map's orbit from the first Q configuration (step 27)
never reaches a one-block word `[2a+2]` with counter low part `a` and no gaps (counter value exactly
`2 ^ (bw W - 1)` at a one-block anomaly), the machine never halts from blank tape. -/
theorem not_halts_of_no_pow (h : ∀ k a, brun k start ≠ some ⟨[2 * a + 2], a, []⟩) : ¬ HaltsFromBlank := by
  have hno : ∀ j c, brun j start = some c → ¬ bad c := by
    rintro j ⟨W, a, G⟩ hr ⟨x, hW, hG, hx⟩
    simp only at hW hG hx
    subst hW hG hx
    exact h j a hr
  exact not_halts_of_races (fun k c hr => J_notlost (J_orbit start J_start k hno c hr))

end H98225

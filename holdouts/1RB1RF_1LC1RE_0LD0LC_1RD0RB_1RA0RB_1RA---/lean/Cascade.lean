import XRace

/-! (header to be written) -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace H65140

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



/-! ## Shared word lemmas (as in 1RB1RF_1LC1RE_0LD0LC_1RD0RB_1RA0RB_1RC---) -/

theorem pow_succ2 (n : Nat) : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; omega

theorem pow_succ4 (n : Nat) : 2 ^ (n + 2) = 4 * 2 ^ n := by rw [Nat.pow_succ, Nat.pow_succ]; omega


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

theorem addh_zero : ∀ W : List Nat, addh 0 W = W
  | [] => rfl
  | _ :: _ => rfl


/-- The word's last block is even: a cascade has just ended and an anomaly inside the word comes next. -/
def ev : List Nat → Bool
  | x :: _ :: _ => x % 2 == 0
  | _ => false


/-- The bits that blocks put in front of a word add, counted from above and from below. -/
def Eb : List Nat → Nat
  | [] => 0
  | b :: C => (b + 1) / 2 + Eb C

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
theorem wn_ltH {W : List Nat} (h : goodH W) : wn W + 1 ≤ 2 ^ bw W := by
  match W, h with
  | [x], h => exact wn_lt h
  | x :: y :: V, h =>
    have h1 := wn_lt h.2
    have hx := h.1
    rw [wn_cons, bw_cons, Nat.pow_add]
    have e : 2 ^ ((x + 1) / 2) = 2 * 2 ^ ((x - 1) / 2) := by
      rw [← pow_succ2]; congr 1; omega
    rw [e]
    have hQ : 1 ≤ 2 ^ ((x - 1) / 2) := Nat.one_le_two_pow
    have h5 := Nat.mul_le_mul_left (2 * 2 ^ ((x - 1) / 2)) h1
    rw [Nat.mul_add, Nat.mul_one] at h5
    omega

theorem lowv_pos (a : Nat) (G : List Nat) : 1 ≤ lowv a G := by
  cases G with
  | nil => simp only [lowv]; exact Nat.one_le_two_pow
  | cons g G => simp only [lowv]; split <;> have := Nat.one_le_two_pow (n := a - 1) <;> omega


theorem wn_endedH {W : List Nat} (h : goodH W) (he : ended W = true) (hv : ev W = false) : wn W ≤ 1 := by
  match W, h, he, hv with
  | [x], _, _, _ => simp [wn]
  | x :: y :: V, h, he, hv =>
    simp only [ended, ev, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at he hv
    rcases he with ⟨rfl, rfl⟩ | he
    · simp [wn_cons, wn]
    · simp at hv; omega


theorem Eb_append (A B : List Nat) : Eb (A ++ B) = Eb A + Eb B := by
  induction A with
  | nil => simp [Eb]
  | cons b A ih => simp [Eb, ih]; omega

theorem Eb_rep (n b : Nat) : Eb (List.replicate n b) = n * ((b + 1) / 2) := by
  induction n with
  | zero => simp [Eb]
  | succ n ih => simp [List.replicate_succ, Eb, ih, Nat.succ_mul]; omega

theorem Em_append (A B : List Nat) : Em (A ++ B) = Em A + Em B := by
  induction A with
  | nil => simp [Em]
  | cons b A ih => simp [Em, ih]; omega

theorem Em_rep (n b : Nat) : Em (List.replicate n b) = n * ((b - 1) / 2) := by
  induction n with
  | zero => simp [Em]
  | succ n ih => simp [List.replicate_succ, Em, ih, Nat.succ_mul]; omega

theorem inner_facts {x y : Nat} {V : List Nat} (hx : x % 2 = 0 ∧ 2 ≤ x) (hW : goodW (y :: V)) :
    wn (List.replicate ((x - 2) / 2) 1 ++ (y + 2) :: V) + 1 = wn (x :: y :: V) ∧
    bw (List.replicate ((x - 2) / 2) 1 ++ (y + 2) :: V) = bw (x :: y :: V) := by
  obtain ⟨m, rfl⟩ : ∃ m, x = 2 * m + 2 := ⟨(x - 2) / 2, by omega⟩
  rw [show (2 * m + 2 - 2) / 2 = m by omega]
  obtain ⟨o1, o2, _⟩ := ones_grow m ((y + 2) :: V) (by simp)
  have a1 := wn_add2 y V (fun _ => goodW_pos hW)
  have a2 := bw_add2 y V (fun hV => by subst hV; exact hW.2)
  rw [wn_cons, bw_cons, show (2 * m + 2 + 1) / 2 = m + 1 by omega, show (2 * m + 2 - 1) / 2 = m by omega]
  refine ⟨?_, by omega⟩
  rw [← o1, a1, pow_succ2]
  generalize 2 ^ m = P
  generalize wn (y :: V) = w0
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, Nat.mul_assoc]

theorem bump_facts {Y : List Nat} (h : goodW Y) :
    wn (bump Y) = 2 * wn Y ∧ bw (bump Y) = bw Y + 1 ∧ bump Y ≠ [] ∧ goodW (bump Y) := by
  match Y, h with
  | y :: V, h =>
    refine ⟨wn_add2 y V (fun hV => ?_), bw_add2 y V (fun hV => ?_), by simp [bump], goodW_bump h⟩
    · exact goodW_pos h
    · subst hV; exact h.2



theorem addh_facts {Y : List Nat} {j : Nat} (hj : j = 0 ∨ j = 2) (h : goodW Y) :
    wn (addh j Y) = 2 ^ (j / 2) * wn Y ∧ bw (addh j Y) = j / 2 + bw Y ∧ addh j Y ≠ [] := by
  match Y, h with
  | y :: V, h =>
    rcases hj with rfl | rfl
    · simp [addh]
    · obtain ⟨b1, b2, b3, -⟩ := bump_facts (Y := y :: V) h
      simp only [bump] at b1 b2 b3
      simp only [addh]; refine ⟨by rw [b1], by omega, by simp⟩


theorem ev_goodW : ∀ {W : List Nat}, goodW W → ev W = false
  | [_], _ => rfl
  | _ :: _ :: _, h => by simp only [ev]; have := h.1; simp; omega


theorem Em_le_Eb : ∀ C : List Nat, Em C ≤ Eb C
  | [] => Nat.le_refl 0
  | b :: C => by simp only [Em, Eb]; have := Em_le_Eb C; omega


theorem ev_app {C X : List Nat} (hX : X ≠ []) (he : ev (C ++ X) = true) (hC : C ≠ []) :
    ∃ x C0, C = x :: C0 ∧ x % 2 = 0 := by
  match C, X, hX, hC with
  | x :: C0, y :: X0, _, _ =>
    refine ⟨x, C0, rfl, ?_⟩
    cases C0 with
    | nil => simp [ev] at he; exact he
    | cons z C1 => simp [ev] at he; exact he


/-! ## The second misaligned gap -/

/-- The residue of the second misaligned gap, if there is one. -/
def mres2 : List Nat → Option Nat
  | [] => none
  | g :: G => if g % 3 = 2 then mres2 G else mres G

/-- The length the counter has when it reaches the second misaligned gap (or the end). -/
def knext2 : Nat → List Nat → Nat
  | a, [] => a
  | a, g :: G => if g % 3 = 2 then knext2 (a + (g + 1) / 3) G else knext (a + (g + 1) / 3) G

theorem knext_shift : ∀ (G : List Nat) (a d : Nat), knext (a + d) G = knext a G + d
  | [], a, d => by simp [knext]
  | g :: G, a, d => by
    simp only [knext]
    split
    · rw [show a + d + (g + 1) / 3 = a + (g + 1) / 3 + d by omega]; exact knext_shift G _ d
    · omega

theorem knext_ge : ∀ (G : List Nat) (a : Nat), a ≤ knext a G
  | [], a => by simp [knext]
  | g :: G, a => by
    simp only [knext]; split
    · have := knext_ge G (a + (g + 1) / 3); omega
    · omega

theorem knext2_ge : ∀ (G : List Nat) (a : Nat), knext a G ≤ knext2 a G
  | [], a => by simp [knext, knext2]
  | g :: G, a => by
    simp only [knext, knext2]; split
    · exact knext2_ge G _
    · have := knext_ge G (a + (g + 1) / 3); omega

theorem knext2_le : ∀ (G : List Nat) (a : Nat), knext2 a G ≤ a + psum G
  | [], a => by simp [knext2]
  | g :: G, a => by
    simp only [knext2, psum]; split
    · have := knext2_le G (a + (g + 1) / 3); omega
    · have := knext_le G (a + (g + 1) / 3); omega

theorem mres_lt : ∀ {G : List Nat} {r : Nat}, mres G = some r → r ≤ 1
  | g :: G, r, h => by
    simp only [mres] at h; split at h
    · exact mres_lt h
    · cases h; omega

theorem mres2_lt : ∀ {G : List Nat} {r : Nat}, mres2 G = some r → r ≤ 1
  | g :: G, r, h => by
    simp only [mres2] at h; split at h
    · exact mres2_lt h
    · exact mres_lt h

theorem mres_rep2' (t : Nat) (X : List Nat) : mres2 (List.replicate t 2 ++ X) = mres2 X := by
  induction t with
  | zero => rfl
  | succ t ih => simp [List.replicate_succ, mres2, ih]

theorem nz_le : ∀ G : List Nat, nz G ≤ nmis G
  | [] => by simp [nz, nmis]
  | g :: G => by simp only [nz, nmis]; have := nz_le G; split <;> split <;> omega

/-! ## The invariant -/

/-- The numbers of the invariant, by the residues of the first and second misaligned gap: the word's number `w`,
its bit count `B`, the counter's value `v` below the first misaligned gap, the counter's length `K`, the lengths
`e1`, `e2` at the two misaligned gaps.  With no gap pending the word may outgrow `2 ^ (B + 1)` by `2 ^ B` (after a
collision that reads the word's end; the word is then odd).  A pending gap `3q+1` drifts up and the counter stays
within the word; a pending gap `3q` may lose its race (that is the exception).  With two gaps pending, the second is
`3q+1` and the word pays for reaching the first (`3q`) or for the first drifting up to the second (`3q+1`). -/
def Jg : Option Nat → Option Nat → Nat → Nat → Nat → Nat → Nat → Nat → Prop
  | none, _, w, B, v, _, _, _ => w + 2 * v ≤ 2 ^ (B + 1) + 2 ^ B + 1 ∧ (w % 2 = 0 → w + 2 * v ≤ 2 ^ (B + 1) + 1)
  | some 0, none, w, B, v, K, _, _ => w + 2 * v ≤ 2 ^ (B + 1) + 1 ∧ K ≤ B + 1
  | some (_ + 1), none, w, B, v, K, _, _ => w + 2 * v ≤ 2 ^ (B + 1) + 1 ∧ K ≤ B
  | some 0, some r2, w, B, v, K, e1, e2 =>
    r2 = 1 ∧ w + 2 * v ≤ 2 ^ (B + 1) + 1 ∧ K ≤ B ∧ 2 ^ (e1 + 1) + 1 ≤ w + 2 * v ∧
      (e1 + 2 ≤ e2 → 2 ^ (e2 + 1) + 1 ≤ w + 2 * v)
  | some (_ + 1), some r2, w, B, v, K, e1, e2 =>
    r2 = 1 ∧ w + 2 * v ≤ 2 ^ (B + 1) + 1 ∧ K ≤ B ∧ 2 ^ (e2 + 2) + 1 ≤ w + 2 * v + 2 ^ (e1 + 1)

/-- The invariant. -/
def J2 (c : AC) : Prop := goodH c.W ∧ 1 ≤ c.a ∧ nmis c.G ≤ 2 ∧
  Jg (mres c.G) (mres2 c.G) (wn c.W) (bw c.W) (lowv c.a c.G) (c.a + psum c.G) (knext c.a c.G) (knext2 c.a c.G) ∧
  (ev c.W = true → nmis c.G = 0 ∧ c.a + psum c.G + 2 ≤ bw c.W ∧ 2 ^ (c.a + psum c.G + 1) + 1 ≤ wn c.W)

/-- Where the invariant may fail: an anomaly comes next while one gap `3q` is pending (its race is lost), or the
word is one block while one gap `3q+1` is pending and has drifted up to the word's bit count `B`, with the counter's
low part `a` other than `B - 1`. -/
def Xc (c : AC) : Prop :=
  ((ended c.W = true ∨ (oneW c.W = true ∧ c.a = 1)) ∧ nmis c.G = 1 ∧ nz c.G = 1) ∨
    (∃ x, c.W = [x] ∧ nmis c.G = 1 ∧ mres c.G = some 1 ∧ knext c.a c.G = bw c.W ∧ c.a + 1 ≠ bw c.W)

theorem ended_of_oneW : ∀ {W : List Nat}, oneW W = true → ended W = true
  | [1, _], _ => rfl

theorem mres_mres2 : ∀ {G : List Nat}, mres2 G ≠ none → mres G ≠ none
  | g :: G, h => by
    simp only [mres2, mres] at h ⊢; split
    · exact mres_mres2 (by simpa [*] using h)
    · simp

theorem nmis_two : ∀ {G : List Nat}, 2 ≤ nmis G → mres2 G ≠ none
  | g :: G, h => by
    simp only [nmis, mres2] at h ⊢; split
    · rename_i hg; rw [if_pos hg] at h; exact nmis_two (by omega)
    · rename_i hg; rw [if_neg hg] at h
      intro e; rw [mres_none] at e; omega

/-- Two gaps pending: the word cannot be at its end. -/
theorem fuel_two {W : List Nat} {a : Nat} {G : List Nat} {r1 r2 : Nat} (ha : 1 ≤ a)
    (hm1 : mres G = some r1) (hm2 : mres2 G = some r2)
    (hJ : Jg (some r1) (some r2) (wn W) (bw W) (lowv a G) (a + psum G) (knext a G) (knext2 a G)) :
    2 ≤ wn W := by
  have h1 := lowv_lt1 G ha
  have h2 := knext2_ge G a
  have h3 := pow_le (show knext a G + 2 ≤ knext2 a G + 2 by omega)
  have h4 := pow_succ2 (knext a G)
  have h5 := pow_succ4 (knext a G)
  match r1, hJ with
  | 0, hJ => simp only [Jg] at hJ; omega
  | _ + 1, hJ => simp only [Jg] at hJ; omega

theorem hcoll_mres2 {G : List Nat} (h : hcoll G = true) : mres2 G = some 0 := by
  unfold hcoll at h
  have hsp := lead2_spec G
  split at h
  · rename_i t hh G0 e
    rw [e] at hsp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hh1, h2⟩ := h
    split at h2
    · rename_i u S' ez
      rw [hsp, mres_rep2']
      have := zs_spec ez
      rw [flat_rl] at this
      rw [this]
      simp only [mres2, show hh % 3 ≠ 2 by omega, if_false]
      rw [mres_rep2]; simp [mres]
    · cases h2
  · cases h

/-- The invariant rules out a lost race, away from the exception. -/
theorem J2_notlost {c : AC} (hJ : J2 c) (hX : ¬ Xc c) : ¬ lost c := by
  obtain ⟨W, a, G⟩ := c
  obtain ⟨hW, ha, hG, hn, hE⟩ := hJ
  simp only at hW ha hG hn hE
  have two : ended W = true → 2 ≤ nmis G → False := by
    intro hend h2
    have m2 := nmis_two h2
    have m1 := mres_mres2 m2
    obtain ⟨r1, e1⟩ := Option.ne_none_iff_exists'.mp m1
    obtain ⟨r2, e2⟩ := Option.ne_none_iff_exists'.mp m2
    rw [e1, e2] at hn
    have hw := fuel_two ha e1 e2 hn
    cases hv : ev W with
    | true => have := (hE hv).1; omega
    | false => have := wn_endedH hW hend hv; omega
  rintro (⟨hend, h2⟩ | ⟨h1, ha1, h2⟩ | ⟨ha1, hc⟩)
  · exact two hend h2
  · simp only at h1 ha1 h2
    have hend := ended_of_oneW h1
    have hz := nz_le G
    rcases Nat.lt_or_ge (nmis G) 2 with h3 | h3
    · exact hX (Or.inl ⟨Or.inr ⟨h1, ha1⟩, (by omega : nmis G = 1), (by omega : nz G = 1)⟩)
    · exact two hend h3
  · have e2 := hcoll_mres2 hc
    have m1 := mres_mres2 (G := G) (by rw [e2]; simp)
    obtain ⟨r1, e1⟩ := Option.ne_none_iff_exists'.mp m1
    rw [e1, e2] at hn
    match r1, hn with
    | 0, hn => simp only [Jg] at hn; omega
    | _ + 1, hn => simp only [Jg] at hn; omega

theorem J2_inv {c : AC} (hJ : J2 c) : Inv c := ⟨hJ.1, hJ.2.1, hJ.2.2.1⟩

/-! ## Regular steps -/

theorem knext2_rep2 : ∀ (t a : Nat) (X : List Nat), knext2 a (List.replicate t 2 ++ X) = knext2 (a + t) X
  | 0, a, X => by simp
  | t + 1, a, X => by
    simp only [List.replicate_succ, List.cons_append, knext2, show (2 : Nat) % 3 = 2 from rfl, if_true]
    rw [knext2_rep2 t]; congr 1; omega

theorem knext2_mis {g : Nat} (a : Nat) (G : List Nat) (hg : g % 3 ≠ 2) :
    knext2 a (g :: G) = knext (a + (g + 1) / 3) G := by
  simp [knext2, hg]

theorem mres2_mis {g : Nat} (G : List Nat) (hg : g % 3 ≠ 2) : mres2 (g :: G) = mres G := by
  simp [mres2, hg]

theorem sub3_2 {h : Nat} (b : Nat) (G : List Nat) (h3 : 3 ≤ h) :
    knext2 (b + 1) ((h - 3) :: G) = knext2 b (h :: G) ∧ mres2 ((h - 3) :: G) = mres2 (h :: G) := by
  have hm : (h - 3) % 3 = h % 3 := by omega
  simp only [knext2, mres2, hm]
  have e1 : b + 1 + (h - 3 + 1) / 3 = b + (h + 1) / 3 := by omega
  rw [e1]; exact ⟨by split <;> rfl, trivial⟩

/-- The wide step's new gap `3(a-2)+2` in front: one more unit below, the same misaligned gaps. -/
theorem wide_facts {a : Nat} (G : List Nat) (ha : 2 ≤ a) :
    lowv 1 ((3 * (a - 2) + 2) :: G) = lowv a G + 1 ∧ knext 1 ((3 * (a - 2) + 2) :: G) = knext a G ∧
    knext2 1 ((3 * (a - 2) + 2) :: G) = knext2 a G ∧ mres ((3 * (a - 2) + 2) :: G) = mres G ∧
    mres2 ((3 * (a - 2) + 2) :: G) = mres2 G ∧ 1 + psum ((3 * (a - 2) + 2) :: G) = a + psum G ∧
    nmis ((3 * (a - 2) + 2) :: G) = nmis G := by
  have hm : (3 * (a - 2) + 2) % 3 = 2 := by omega
  have e : 1 + (3 * (a - 2) + 2 + 1) / 3 = a := by omega
  simp only [lowv, knext, knext2, mres, mres2, psum, nmis, hm, if_true, e]
  simp; omega

/-- A regular step: the word's number drops by 2, the counter's value grows by 1, the misaligned gaps stay. -/
theorem Jg_reg {m1 m2 : Option Nat} {w B v K e1 e2 w' K' : Nat} (h : Jg m1 m2 w B v K e1 e2) (hw : w' + 2 = w)
    (hK : m1 ≠ none → K' = K) : Jg m1 m2 w' B (v + 1) K' e1 e2 := by
  match m1, m2, h with
  | none, _, h => simp only [Jg] at h ⊢; omega
  | some 0, none, h => have := hK (by simp); simp only [Jg] at h ⊢; omega
  | some (_ + 1), none, h => have := hK (by simp); simp only [Jg] at h ⊢; omega
  | some 0, some _, h => have := hK (by simp); simp only [Jg] at h ⊢; omega
  | some (_ + 1), some _, h => have := hK (by simp); simp only [Jg] at h ⊢; omega

theorem J2_reg {W W' : List Nat} {a a' : Nat} {G G' : List Nat} (hJ : J2 ⟨W, a, G⟩) (hW' : goodW W')
    (ha' : 1 ≤ a') (hG' : nmis G' = nmis G) (hw : wn W' + 2 = wn W) (hB : bw W' = bw W)
    (hv : lowv a' G' = lowv a G + 1) (hm : mres G' = mres G) (hm2 : mres2 G' = mres2 G)
    (hK : mres G ≠ none → a' + psum G' = a + psum G) (he1 : mres G ≠ none → knext a' G' = knext a G)
    (he2 : mres G ≠ none → knext2 a' G' = knext2 a G) : J2 ⟨W', a', G'⟩ := by
  obtain ⟨_, _, hG, hn, _⟩ := hJ
  simp only at hG
  refine ⟨goodH_of_goodW hW', ha', by simp only; omega, ?_, fun he => by rw [ev_goodW hW'] at he; cases he⟩
  simp only at hn ⊢
  rw [hm, hm2, hv, hB]
  cases e : mres G with
  | none => rw [e] at hn; simp only [Jg] at hn ⊢; omega
  | some r =>
    rw [he1 (by simp [e]), he2 (by simp [e])]
    exact Jg_reg (by rw [← e]; exact hn) hw (fun _ => hK (by simp [e]))

/-! ## The anomalies -/

theorem nmis_one : ∀ {G : List Nat} {r : Nat}, mres G = some r → mres2 G = none → nmis G = 1
  | g :: G, r, h1, h2 => by
    simp only [mres, mres2, nmis] at h1 h2 ⊢
    split at h1
    · rename_i hg; rw [if_pos hg] at h2; rw [if_pos hg]; have := nmis_one h1 h2; omega
    · rename_i hg; rw [if_neg hg] at h2; rw [if_neg hg]; rw [mres_none] at h2; omega

theorem nz_pos : ∀ {G : List Nat}, mres G = some 0 → 1 ≤ nz G
  | g :: G, h => by
    simp only [mres, nz] at h ⊢
    split at h
    · have := nz_pos h; omega
    · simp only [Option.some.injEq] at h; rw [if_pos h]; omega

theorem mres_some {G : List Nat} {r : Nat} (h : mres G = some r) : r = 0 ∨ r = 1 := by
  have := mres_lt h; omega

/-- The new gap `3(a-1)` of the anomaly `[x]`. -/
theorem an1_gap {a : Nat} (G : List Nat) (ha : 1 ≤ a) :
    lowv 1 ((3 * (a - 1)) :: G) = 1 ∧ knext 1 ((3 * (a - 1)) :: G) = a ∧ mres ((3 * (a - 1)) :: G) = some 0 ∧
    mres2 ((3 * (a - 1)) :: G) = mres G ∧ knext2 1 ((3 * (a - 1)) :: G) = knext a G ∧
    1 + psum ((3 * (a - 1)) :: G) = a + psum G := by
  have h3 : (3 * (a - 1)) % 3 ≠ 2 := by omega
  rw [lowv_mis _ _ h3, knext_mis _ _ h3, mres_mis _ h3, mres2_mis _ h3, knext2_mis _ _ h3]
  simp only [psum]
  refine ⟨by simp, by omega, by congr 1; omega, trivial, by congr 1; omega, by omega⟩

/-- The new gap `3(a-2)+1` of the anomaly `[1, x]`. -/
theorem an2_gap {a : Nat} (G : List Nat) (ha : 2 ≤ a) :
    lowv 1 ((3 * (a - 2) + 1) :: G) = 1 ∧ knext 1 ((3 * (a - 2) + 1) :: G) = a - 1 ∧
    mres ((3 * (a - 2) + 1) :: G) = some 1 ∧ mres2 ((3 * (a - 2) + 1) :: G) = mres G ∧
    knext2 1 ((3 * (a - 2) + 1) :: G) + 1 = knext a G ∧
    1 + psum ((3 * (a - 2) + 1) :: G) + 1 = a + psum G := by
  have h3 : (3 * (a - 2) + 1) % 3 ≠ 2 := by omega
  rw [lowv_mis _ _ h3, knext_mis _ _ h3, mres_mis _ h3, mres2_mis _ h3, knext2_mis _ _ h3]
  simp only [psum]
  have e := knext_shift G (a - 1) 1
  rw [show a - 1 + 1 = a by omega] at e
  refine ⟨by simp, by omega, by congr 1; omega, trivial, ?_, by omega⟩
  rw [show 1 + (3 * (a - 2) + 1 + 1) / 3 = a - 1 by omega]; omega

theorem pow_lt_of {K B v : Nat} (hK : 1 ≤ K) (hv : 2 ^ (K - 1) ≤ v) (h : 2 * v ≤ 2 ^ (B + 1) + 1) :
    K ≤ B + 1 := by
  rcases Nat.lt_or_ge (B + 1) K with h1 | h1
  · have := pow_le (show B + 2 ≤ K by omega)
    have := two_pow_pred hK
    have := pow_succ4 B; have := pow_succ2 B
    have := Nat.one_le_two_pow (n := B)
    omega
  · exact h1

/-- The anomaly `[x]`. -/
theorem J2_an1 {x a : Nat} {G : List Nat} (hJ : J2 ⟨[x], a, G⟩) (hX : ¬ Xc ⟨[x], a, G⟩)
    (hx : x % 2 = 0 ∧ 2 ≤ x) (hG' : nmis ((3 * (a - 1)) :: G) ≤ 2) : J2 ⟨fresh x, 1, (3 * (a - 1)) :: G⟩ := by
  obtain ⟨hW, ha, hG, hn, hE⟩ := hJ
  simp only at hW ha hG hn hE
  obtain ⟨f1, f2, f3⟩ := fresh_facts ((x - 2) / 2)
  have f1' : wn (fresh x) + 1 = 2 ^ ((x - 2) / 2) := f1
  have f2' : bw (fresh x) = (x - 2) / 2 := f2
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := an1_gap G ha
  have hW' : goodW (fresh x) := goodW_fresh hx
  refine ⟨goodH_of_goodW hW', Nat.le_refl 1, hG', ?_, fun he => by rw [ev_goodW hW'] at he; cases he⟩
  simp only
  rw [g1, g2, g3, g4, g5, g6, f2']
  have w0 : wn [x] = 0 := rfl
  have b0 : bw [x] = (x - 2) / 2 := rfl
  rw [w0, b0] at hn
  have hP := pow_succ2 ((x - 2) / 2)
  have hv1 := lowv_lt1 G ha
  have hk1 := knext_ge G a
  have hk2 := knext_le G a
  cases e1 : mres G with
  | none =>
    rw [e1] at hn
    simp only [Jg] at hn ⊢
    have hal := lowv_top G a ha e1
    have hU := hn.2 (by decide)
    refine ⟨by omega, ?_⟩
    exact pow_lt_of (by omega) hal (by omega)
  | some r =>
    rcases mres_some e1 with rfl | rfl
    · exfalso; apply hX; left
      refine ⟨Or.inl rfl, ?_, ?_⟩ <;> simp only
      · cases e2 : mres2 G with
        | none => exact nmis_one e1 e2
        | some r2 =>
          rw [e1, e2] at hn
          have := fuel_two (W := [x]) ha e1 e2 (by rw [w0, b0]; exact hn); simp [wn] at this
      · have := nz_pos e1; have := nz_le G
        cases e2 : mres2 G with
        | none => have := nmis_one e1 e2; omega
        | some r2 =>
          rw [e1, e2] at hn
          have := fuel_two (W := [x]) ha e1 e2 (by rw [w0, b0]; exact hn); simp [wn] at this
    · cases e2 : mres2 G with
      | some r2 =>
        rw [e1, e2] at hn
        have := fuel_two (W := [x]) ha e1 e2 (by rw [w0, b0]; exact hn); simp [wn] at this
      | none =>
        rw [e1, e2] at hn
        simp only [Jg] at hn ⊢
        have hnot : ¬ (knext a G = (x - 2) / 2 ∧ a + 1 ≠ (x - 2) / 2) := by
          rintro ⟨h1, h2⟩
          exact hX (Or.inr ⟨x, rfl, nmis_one e1 e2, e1, h1, h2⟩)
        have hf : ∀ n, n + 1 ≤ (x - 2) / 2 → 2 ^ (n + 1) + 1 ≤ wn (fresh x) + 2 * 1 := by
          intro n hn'
          have := pow_le hn'; have := Nat.one_le_two_pow (n := (x - 2) / 2); omega
        refine ⟨trivial, by omega, by omega, hf a (by omega), fun h2 => hf (knext a G) (by omega)⟩

theorem pow_le_of3 {K B v : Nat} (hK : 1 ≤ K) (hv : 2 ^ (K - 1) ≤ v) (h : 2 * v ≤ 2 ^ (B + 1) + 2 ^ B + 1) :
    K ≤ B + 2 := by
  rcases Nat.lt_or_ge (B + 2) K with h1 | h1
  · have := pow_le (show B + 3 ≤ K by omega)
    have := two_pow_pred hK
    have e : 2 ^ (B + 3) = 8 * 2 ^ B := by rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    have := pow_succ2 B
    have := Nat.one_le_two_pow (n := B)
    omega
  · exact h1

/-- The anomaly `[1, x]` with a counter of at least two units. -/
theorem J2_an2 {x a : Nat} {G : List Nat} (hJ : J2 ⟨[1, x], a, G⟩) (hX : ¬ Xc ⟨[1, x], a, G⟩)
    (hx : x % 2 = 0 ∧ 2 ≤ x) (ha2 : 2 ≤ a) (hG' : nmis ((3 * (a - 2) + 1) :: G) ≤ 2) :
    J2 ⟨3 :: fresh x, 1, (3 * (a - 2) + 1) :: G⟩ := by
  obtain ⟨hW, ha, hG, hn, hE⟩ := hJ
  simp only at hW ha hG hn hE
  obtain ⟨f1, f2, f3⟩ := fresh_facts ((x - 2) / 2)
  have w3 : wn (3 :: fresh x) + 2 = 4 * 2 ^ ((x - 2) / 2) := by
    rw [wn_three _ f3]; have : wn (fresh x) + 1 = 2 ^ ((x - 2) / 2) := f1; omega
  have b3 : bw (3 :: fresh x) = (x - 2) / 2 + 2 := by rw [bw_three _ f3]; have : bw (fresh x) = (x - 2) / 2 := f2; omega
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := an2_gap G ha2
  have hW' : goodW (3 :: fresh x) := goodW_cons_odd (by decide) (goodW_fresh hx)
  refine ⟨goodH_of_goodW hW', Nat.le_refl 1, hG', ?_, fun he => by rw [ev_goodW hW'] at he; cases he⟩
  simp only
  rw [g1, g2, g3, g4, b3]
  have w0 : wn [1, x] = 1 := by simp [wn]
  have b0 : bw [1, x] = (x - 2) / 2 + 1 := by simp [bw]; omega
  rw [w0, b0] at hn
  have hP := pow_succ2 ((x - 2) / 2)
  have hP4 := pow_succ4 ((x - 2) / 2)
  have hv1 := lowv_lt1 G ha
  have hk1 := knext_ge G a
  have hk2 := knext_le G a
  have two : ∀ r1 r2, mres G = some r1 → mres2 G = some r2 → False := by
    intro r1 r2 e1 e2
    rw [e1, e2] at hn
    have := fuel_two (W := [1, x]) ha e1 e2 (by rw [w0, b0]; exact hn); rw [w0] at this; omega
  cases e1 : mres G with
  | none =>
    rw [e1] at hn
    simp only [Jg] at hn ⊢
    have hal := lowv_top G a ha e1
    have hK := pow_le_of3 (by omega) hal (show 2 * lowv a G ≤ 2 ^ ((x - 2) / 2 + 1 + 1) + 2 ^ ((x - 2) / 2 + 1) + 1 by omega)
    have := pow_succ2 ((x - 2) / 2 + 2)
    refine ⟨by omega, by omega⟩
  | some r =>
    rcases mres_some e1 with rfl | rfl
    · exfalso; apply hX; left
      cases e2 : mres2 G with
      | some r2 => exact (two _ _ e1 e2).elim
      | none =>
        have := nmis_one e1 e2
        have := nz_pos e1; have := nz_le G
        exact ⟨Or.inl rfl, (by simp only; omega), (by simp only; omega)⟩
    · cases e2 : mres2 G with
      | some r2 => exact (two _ _ e1 e2).elim
      | none =>
        rw [e1, e2] at hn
        simp only [Jg] at hn ⊢
        have := pow_le (show knext a G + 1 ≤ (x - 2) / 2 + 2 by omega)
        have := pow_succ2 ((x - 2) / 2 + 2)
        have := Nat.one_le_two_pow (n := a - 1 + 1)
        have e : knext2 1 ((3 * (a - 2) + 1) :: G) + 2 = knext a G + 1 := by omega
        rw [e]
        refine ⟨trivial, by omega, by omega, by omega⟩

/-! ## Collisions that grow the word -/

/-- A collision on a pending gap `3q` that multiplies the word by at least 4: the new configuration satisfies the
invariant if its counter is shorter than the new word by a bit and, when two gaps stay pending, the second one is
`3q+1` and was already pending (so the old word paid for it). -/
theorem Jg_grow {r2 m1' m2' : Option Nat} {w B v K e1 e2 w' B' v' K' e1' e2' : Nat}
    (h : Jg (some 0) r2 w B v K e1 e2) (hv : v + 1 = 2 ^ e1)
    (hw' : 4 * (w - 2) + 1 ≤ w') (hB' : w' + 1 ≤ 2 ^ B') (hKB : K' + 1 ≤ B')
    (hv' : v' + 1 ≤ 2 ^ e1') (he' : e1' ≤ e2') (hvK : v' + 1 ≤ 2 ^ K')
    (h2 : m2' ≠ none → m2' = some 1 ∧ r2 = some 1 ∧ e2' ≤ e2 ∧ e1 + 2 ≤ e2)
    (hm1 : ∀ r, m1' = some r → r ≤ 1) :
    Jg m1' m2' w' B' v' K' e1' e2' := by
  have hKB2 := pow_le hKB
  have hK2 := pow_succ2 K'
  have hB2 := pow_succ2 B'
  have hU : w' + 2 * v' ≤ 2 ^ (B' + 1) + 1 := by omega
  have fuel : m2' ≠ none → 2 ^ (e2 + 2) + 1 ≤ w' := by
    intro hm
    obtain ⟨-, hr, -, he⟩ := h2 hm
    subst hr
    simp only [Jg] at h
    obtain ⟨-, -, -, -, hb⟩ := h
    have h3 := hb he
    have := pow_le (show e1 + 2 ≤ e2 by omega)
    have := pow_succ2 e1; have := pow_succ4 e1; have := pow_succ2 e2; have := pow_succ4 e2
    omega
  match m1', m2', hm1 with
  | none, _, _ => simp only [Jg]; have := Nat.one_le_two_pow (n := B'); omega
  | some 0, none, _ => simp only [Jg]; omega
  | some (_ + 1), none, _ => simp only [Jg]; omega
  | some 0, some r, _ =>
    obtain ⟨hr, -, he2, -⟩ := h2 (by simp)
    have hf := fuel (by simp)
    simp only [Option.some.injEq] at hr
    simp only [Jg]
    have := pow_le (show e1' + 1 ≤ e2 + 2 by omega)
    have := pow_le (show e2' + 1 ≤ e2 + 2 by omega)
    exact ⟨hr, hU, by omega, by omega, fun _ => by omega⟩
  | some (r + 1), some r', hm =>
    obtain ⟨hr, -, he2, -⟩ := h2 (by simp)
    have hf := fuel (by simp)
    simp only [Option.some.injEq] at hr
    simp only [Jg]
    have := pow_le (show e2' + 2 ≤ e2 + 2 by omega)
    exact ⟨hr, hU, by omega, by omega⟩

theorem coll_rows1 {s p g U : Nat} {C : List Nat} {a' d : Nat} (h : coll s p g U = some (C, a', d)) :
    g = 0 ∧ a' = 1 ∧ C ≠ [] ∧ d ≤ 1 ∧ 1 ≤ Eb C := by
  unfold coll at h
  split at h <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [Eb] <;> omega

/-- The counter facts of a collision on a gap 0 after `t` gaps of 2. -/
theorem zero_facts (t : Nat) (G0 : List Nat) :
    lowv 1 (List.replicate t 2 ++ 0 :: G0) + 1 = 2 ^ (t + 1) ∧ knext 1 (List.replicate t 2 ++ 0 :: G0) = t + 1 ∧
    mres (List.replicate t 2 ++ 0 :: G0) = some 0 ∧ mres2 (List.replicate t 2 ++ 0 :: G0) = mres G0 ∧
    knext2 1 (List.replicate t 2 ++ 0 :: G0) = knext (t + 1) G0 ∧
    psum (List.replicate t 2 ++ 0 :: G0) = t + psum G0 := by
  have r1 := lowv_rep2 t 1 (0 :: G0) (Nat.le_refl 1)
  rw [lowv_mis _ _ (by decide)] at r1
  simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add] at r1
  rw [knext_rep2, knext_mis _ _ (by decide), mres_rep2, mres_mis _ (by decide), mres_rep2', mres2_mis _ (by decide),
    knext2_rep2, knext2_mis _ _ (by decide), psum_rep2]
  have := pow_succ2 t
  rw [show 1 + t - 1 = t by omega] at r1
  refine ⟨by omega, by omega, rfl, rfl, by congr 1; omega, by simp [psum]⟩

theorem mres2_none : ∀ {G : List Nat}, nmis G ≤ 1 → mres2 G = none
  | [], _ => rfl
  | g :: G, h => by
    simp only [nmis] at h; simp only [mres2]
    split
    · rename_i hg; rw [if_pos hg] at h; exact mres2_none (by omega)
    · rename_i hg; rw [if_neg hg] at h; exact (mres_none G).2 (by omega)

/-- The collisions of `astep` (a gap 0, at most one gap of 2 behind it, then the end or a gap of at least 5). -/
theorem J2_coll {W : List Nat} {t : Nat} {G0 : List Nat} {C : List Nat} {a2 d : Nat} {G' : List Nat}
    (hJ : J2 ⟨W, 1, List.replicate t 2 ++ 0 :: G0⟩) (hWg : goodW W) (hw2 : 2 ≤ wn W)
    (hc : coll (t / 2) (t % 2) 0 (lead2 G0).1 = some (C, a2, d))
    (hG' : (lead2 G0).2 = [] ∧ G' = [] ∨ ∃ h' G1, (lead2 G0).2 = h' :: G1 ∧ 5 ≤ h' ∧ G' = (h' - 5 + d) :: G1)
    (hn' : nmis G' ≤ 2) :
    J2 ⟨C ++ bump (phi (phi W)), a2, G'⟩ := by
  obtain ⟨_, _, hG, hn, -⟩ := hJ
  simp only at hG hn
  obtain ⟨-, ha2, hC0, hd, hE⟩ := coll_rows1 hc
  subst ha2
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := zero_facts t G0
  rw [z3, z4, z2, z5] at hn
  obtain ⟨p1, p2, p3⟩ := wn_phi2 hWg hw2
  obtain ⟨b1, b2, b3, b4⟩ := bump_facts p3
  have hgW := goodW_append (coll_spec hc).2 b4
  obtain ⟨w1, -, w3, -⟩ := wn_app C b3
  have hwl := wn_lt hgW
  have hsp := lead2_spec G0
  generalize (lead2 G0).1 = U at hsp hc
  have hKB : 1 + psum (List.replicate t 2 ++ 0 :: G0) ≤ bw W + 1 := by
    cases e : mres G0 with
    | none => rw [e] at hn; simp only [Jg] at hn; omega
    | some r => rw [e] at hn; match r, hn with
      | 0, hn => simp only [Jg] at hn; omega
      | _ + 1, hn => simp only [Jg] at hn; omega
  rw [z6] at hKB
  have hw' : 4 * (wn W - 2) + 1 ≤ wn (C ++ bump (phi (phi W))) := by
    have := pow_le hE; simp at this
    have := Nat.mul_le_mul_right (wn (bump (phi (phi W)))) this
    have := wn_app1 hC0 b3
    omega
  refine ⟨goodH_of_goodW hgW, Nat.le_refl 1, hn', ?_, fun he => by rw [ev_goodW hgW] at he; cases he⟩
  simp only
  have hv' := lowv_lt1 G' (Nat.le_refl 1)
  have hk' := knext_le G' 1
  have hk2 := knext2_ge G' 1
  have hk3 := knext2_le G' 1
  refine Jg_grow (e1 := t + 1) hn (by omega) hw' (by omega) ?_ hv' hk2 (by have := pow_le hk'; omega) ?_ (fun r e => mres_lt e)
  · -- the counter after is shorter than the word after by a bit
    rw [w3, b2, p2]
    rcases hG' with ⟨hR, rfl⟩ | ⟨h', G1, hR, h5, rfl⟩
    · simp only [psum]; omega
    · rw [hR] at hsp
      have : psum G0 = U + ((h' + 1) / 3 + psum G1) := by rw [hsp, psum_rep2]; rfl
      simp only [psum]; omega
  · -- two gaps after: the second was pending before, behind the first by two bits
    intro hm
    rcases hG' with ⟨hR, rfl⟩ | ⟨h', G1, hR, h5, rfl⟩
    · simp [mres2] at hm
    · rw [hR] at hsp
      have e2 : knext (t + 1) G0 = knext (t + 1 + U + (h' + 1) / 3) G1 ∨ h' % 3 ≠ 2 := by
        by_cases h2 : h' % 3 = 2
        · left; rw [hsp, knext_rep2]; simp only [knext, h2, if_true]
        · right; exact h2
      have m0 : mres G0 = mres (h' :: G1) := by rw [hsp, mres_rep2]
      have hnG : nmis (List.replicate t 2 ++ 0 :: G0) = 1 + nmis (h' :: G1) := by
        rw [nmis_append, nmis_rep]; simp only [nmis]; rw [hsp, nmis_append, nmis_rep]; simp [nmis]
      rw [m0] at hn
      simp only [mres2] at hm
      by_cases hg : (h' - 5 + d) % 3 = 2
      · rw [if_pos hg] at hm
        -- the first gap after is aligned: `h'` was a misaligned second gap and nothing is behind
        exfalso; apply hm
        have hh : h' % 3 ≠ 2 := by omega
        simp only [nmis, hh, if_false] at hnG
        exact mres2_none (by omega)
      · rw [if_neg hg] at hm
        have hh : h' % 3 = 2 := by
          by_cases hh : h' % 3 = 2
          · exact hh
          · exfalso
            simp only [nmis, hh, if_false] at hnG
            exact hm ((mres_none G1).2 (by omega))
        have m1 : mres (h' :: G1) = mres G1 := by simp [mres, hh]
        rw [m1] at hn
        obtain ⟨r, er⟩ := Option.ne_none_iff_exists'.mp hm
        rw [er] at hn
        simp only [Jg] at hn
        obtain ⟨rfl, -⟩ := hn
        rcases e2 with e2 | e2
        · rw [e2, knext2_mis _ _ hg]
          have s1 := knext_shift G1 (1 + (h' - 5 + d + 1) / 3) (t + 1 + U + (h' + 1) / 3 - (1 + (h' - 5 + d + 1) / 3))
          rw [show 1 + (h' - 5 + d + 1) / 3 + (t + 1 + U + (h' + 1) / 3 - (1 + (h' - 5 + d + 1) / 3)) =
            t + 1 + U + (h' + 1) / 3 by omega] at s1
          have := knext_ge G1 (t + 1 + U + (h' + 1) / 3)
          exact ⟨by simp only [mres2, hg, if_false, er], by rw [m0, m1, er], by omega, by omega⟩
        · exact absurd hh e2

/-! ## The steps of `astep` -/

theorem J2_astep (c c' : AC) (hJ : J2 c) (hX : ¬ Xc c) (h : astep c = some c') : J2 c' := by
  obtain ⟨_, ha', hG'⟩ := astep_inv c c' (J2_inv hJ) (J2_notlost hJ hX) h
  obtain ⟨W, a, G⟩ := c
  have hJ0 := hJ
  obtain ⟨hW, ha, hG, hn, -⟩ := hJ
  simp only at hW ha hG hn
  unfold astep at h
  split at h
  · -- the anomaly `[x]`
    rename_i x hWx
    simp only at hWx; subst hWx
    by_cases hc : x % 2 = 0 ∧ 2 ≤ x ∧ 1 ≤ a
    · rw [ite_t hc] at h; cases h
      exact J2_an1 hJ0 hX ⟨hc.1, hc.2.1⟩ hG'
    · rw [ite_f hc] at h; cases h
  · -- the anomaly `[1, x]`
    rename_i x hWx
    simp only at hWx; subst hWx
    by_cases hx : x % 2 = 0 ∧ 2 ≤ x
    · rw [ite_t hx] at h
      by_cases h2 : 2 ≤ a
      · rw [ite_t h2] at h; cases h
        exact J2_an2 hJ0 hX hx h2 hG'
      · rw [ite_f h2] at h; cases h
    · rw [ite_f hx] at h; cases h
  · rename_i hne1 hne2
    by_cases hw : wshape W = true
    · rw [ite_t hw] at h
      have hWg := goodW_of_wshape hW hw
      have hw2 := wn_ge2_of_wshape hWg hw
      obtain ⟨p1, p2, p3⟩ := wn_phi2 hWg hw2
      by_cases h2 : 2 ≤ a
      · -- the wide step
        rw [ite_t h2] at h; cases h
        obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := wide_facts G h2
        exact J2_reg hJ0 p3 (Nat.le_refl 1) q7 p1 p2 q1 q4 q5 (fun _ => q6) (fun _ => q2) (fun _ => q3)
      · rw [ite_f h2] at h
        by_cases h1 : a = 1
        · rw [ite_t h1] at h
          subst h1
          have hsp := lead2_spec G
          split at h
          · -- the unit step that ends the gaps
            rename_i t e
            cases h
            rw [e] at hsp; simp only [List.append_nil] at hsp
            have r1 := lowv_rep2 t 1 [] (by omega)
            simp only [List.append_nil, lowv] at r1
            have hm : mres G = none := by rw [hsp, ← List.append_nil (List.replicate t 2), mres_rep2]; rfl
            have hm2 : mres2 G = none := by rw [hsp, ← List.append_nil (List.replicate t 2), mres_rep2']; rfl
            refine J2_reg hJ0 p3 (by omega) (by rw [hsp, nmis_rep]; simp [nmis]) p1 p2 ?_ (by rw [hm]; rfl)
              (by rw [hm2]; rfl) (fun h => absurd hm h) (fun h => absurd hm h) (fun h => absurd hm h)
            rw [hsp]; simp only [lowv]; rw [show t + 2 - 1 = t + 1 by omega, pow_succ2]
            simp at r1; omega
          · rename_i t hh G0 e
            have hsp' : G = List.replicate t 2 ++ hh :: G0 := by rw [e] at hsp; exact hsp
            by_cases h3 : 3 ≤ hh
            · -- the unit step
              rw [ite_t h3] at h; cases h
              obtain ⟨s1, s2, s3, s4⟩ := lowv_sub3 (G := G0) (t + 1) (by omega) h3
              obtain ⟨s5, s6⟩ := sub3_2 (G := G0) (t + 1) h3
              have r1 := lowv_rep2 t 1 (hh :: G0) (by omega)
              simp only [Nat.sub_self, Nat.pow_zero, Nat.zero_add] at r1 s1
              rw [show t + 1 + 1 = t + 2 from rfl] at s1 s2 s5
              have hnm : nmis ((hh - 3) :: G0) = nmis (hh :: G0) := by
                simp only [nmis, show (hh - 3) % 3 = hh % 3 by omega]
              subst hsp'
              refine J2_reg hJ0 p3 (by omega) (by rw [nmis_append, nmis_rep, hnm]; simp) p1 p2 ?_
                (by rw [mres_rep2, s4]) (by rw [mres_rep2', s6]) (fun _ => ?_) (fun _ => ?_) (fun _ => ?_)
              · rw [Nat.add_comm 1 t] at r1; rw [show t + 1 - 1 = t by omega] at s1; omega
              · rw [psum_rep2]; omega
              · rw [knext_rep2, s2, Nat.add_comm 1 t]
              · rw [knext2_rep2, s5, Nat.add_comm 1 t]
            · rw [ite_f h3] at h
              by_cases hh1 : hh ≤ 1
              · rw [ite_t hh1] at h
                subst hsp'
                split at h
                · rename_i C a2 d hc e3
                  cases h
                  have hg0 := (coll_rows1 hc).1; subst hg0
                  exact J2_coll hJ0 hWg hw2 hc (Or.inl ⟨e3, rfl⟩) hG'
                · rename_i C a2 d h' G1 hc e3
                  by_cases h5 : 5 ≤ h'
                  · rw [ite_t h5] at h; cases h
                    have hg0 := (coll_rows1 hc).1; subst hg0
                    exact J2_coll hJ0 hWg hw2 hc (Or.inr ⟨h', G1, e3, h5, rfl⟩) hG'
                  · rw [ite_f h5] at h; cases h
                · cases h
              · rw [ite_f hh1] at h; cases h
        · rw [ite_f h1] at h; cases h
    · rw [ite_f hw] at h; cases h

/-! ## Normal forms for the rule families -/

/-- Lengths counted from 0, so that a shift of the start is a plain sum. -/
def kn0 (G : List Nat) : Nat := knext 0 G
def kn20 (G : List Nat) : Nat := knext2 0 G

theorem knext2_shift : ∀ (G : List Nat) (a d : Nat), knext2 (a + d) G = knext2 a G + d
  | [], a, d => by simp [knext2]
  | g :: G, a, d => by
    simp only [knext2]
    split
    · rw [show a + d + (g + 1) / 3 = a + (g + 1) / 3 + d by omega]; exact knext2_shift G _ d
    · rw [show a + d + (g + 1) / 3 = a + (g + 1) / 3 + d by omega]; exact knext_shift G _ d

theorem knext_eq (a : Nat) (G : List Nat) : knext a G = a + kn0 G := by
  have := knext_shift G 0 a; simp at this; simp [kn0, this]; omega

theorem knext2_eq (a : Nat) (G : List Nat) : knext2 a G = a + kn20 G := by
  have := knext2_shift G 0 a; simp at this; simp [kn20, this]; omega

theorem kn0_nil : kn0 [] = 0 := rfl
theorem kn20_nil : kn20 [] = 0 := rfl

theorem kn0_cons (g : Nat) (G : List Nat) :
    kn0 (g :: G) = if g % 3 = 2 then (g + 1) / 3 + kn0 G else g / 3 := by
  simp only [kn0, knext]; split
  · rw [knext_eq]; simp [kn0]
  · simp

theorem kn20_cons (g : Nat) (G : List Nat) :
    kn20 (g :: G) = if g % 3 = 2 then (g + 1) / 3 + kn20 G else (g + 1) / 3 + kn0 G := by
  simp only [kn20, knext2]; split
  · rw [knext2_eq]; simp [kn20]
  · rw [knext_eq]; simp

theorem al_rep (n g : Nat) (X : List Nat) (hg : g % 3 = 2) :
    kn0 (List.replicate n g ++ X) = n * ((g + 1) / 3) + kn0 X ∧
    kn20 (List.replicate n g ++ X) = n * ((g + 1) / 3) + kn20 X ∧
    mres (List.replicate n g ++ X) = mres X ∧ mres2 (List.replicate n g ++ X) = mres2 X ∧
    nmis (List.replicate n g ++ X) = nmis X := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i1, i2, i3, i4, i5⟩ := ih
    rw [List.replicate_succ, List.cons_append]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [kn0_cons, if_pos hg, i1, Nat.succ_mul]; omega
    · rw [kn20_cons, if_pos hg, i2, Nat.succ_mul]; omega
    · simp only [mres, hg, if_true, i3]
    · simp only [mres2, hg, if_true, i4]
    · simp only [nmis, hg, if_true, i5]; omega

theorem rep2_n (n : Nat) (X : List Nat) :
    kn0 (List.replicate n 2 ++ X) = n + kn0 X ∧ kn20 (List.replicate n 2 ++ X) = n + kn20 X ∧
    mres (List.replicate n 2 ++ X) = mres X ∧ mres2 (List.replicate n 2 ++ X) = mres2 X ∧
    nmis (List.replicate n 2 ++ X) = nmis X ∧ psum (List.replicate n 2 ++ X) = n + psum X := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := al_rep n 2 X rfl
  simp only [Nat.mul_one, show (2 + 1) / 3 = 1 from rfl] at a1 a2
  exact ⟨a1, a2, a3, a4, a5, by rw [psum_append, psum_rep]; simp⟩

theorem rep5_n (n : Nat) (X : List Nat) :
    kn0 (List.replicate n 5 ++ X) = 2 * n + kn0 X ∧ kn20 (List.replicate n 5 ++ X) = 2 * n + kn20 X ∧
    mres (List.replicate n 5 ++ X) = mres X ∧ mres2 (List.replicate n 5 ++ X) = mres2 X ∧
    nmis (List.replicate n 5 ++ X) = nmis X ∧ psum (List.replicate n 5 ++ X) = 2 * n + psum X := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := al_rep n 5 X rfl
  simp only [show (5 + 1) / 3 = 2 from rfl] at a1 a2
  exact ⟨by omega, by omega, a3, a4, a5, by rw [psum_append, psum_rep]; simp; omega⟩

end H65140

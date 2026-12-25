import Machine

/-!
# The two number bases of 1RB0LD_0RC---_1LD0RF_0LE0RA_0RA1LF_0LA1LB, and how they are exchanged

Between two rare events the tape right of the head is a word of two kinds of digits:

* a binary digit, 4 cells: `1010` (`b0`) or `1000` (`b1`);
* a ternary digit at rest, 3 cells: `101` (`T`).

The head arrives from the left in state C (`cB`) and comes back in state F (`cD`).  `need W` is the number of the
arrival at which the head first gets through the word `W`:

    need [] = 1,   need (b0 W) = 2 need W - 1,   need (b1 W) = 2 need W,   need (T W) = ceil (need W / 3).

* `arrive`: while `need W ≥ 2`, an arrival comes back and replaces `W` by `dec W`; `need_dec`: this lowers `need` by 1.
* `through`: when `need W = 1` the head gets through, and each digit is left in a known state (`Through`): a passed `T` is in
  state 1, 2 or 3 (`010`, `011`, `001`), a passed binary digit reads `0101`.
* `h_*`, `z_*`: the exchange.  An event at the right end sends the head back with a defect `h` (2 cells, `01`) on its
  left.  It moves left through binary digits and through `T` in state 1.  At a `T` in state 2 or 3,
  `T h` becomes `z b` (5 cells each) with `z` one cell `0`; then `b z` becomes `h T`, and `T z` becomes `b` (states 1
  and 2) or `z T` (state 3).  So `T T h` can turn into `b b`: two base-3 digits and the defect become two base-2 digits.
* `h_halt`: the defect `h` next to the four cells `0111` (made by `T z` in state 2) halts the machine.
* `need_lower`, `safe`: `need W ≥ 2 ^ ones W / 3 ^ threes W`, so this halt needs a word with few `b1` for its `T` on the right.

The statements are those of `lean/Digits.lean` of `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`, whose tape turns at the
same places, with states C, F for B, D there.  One move differs: `z_T2'` sends the head right once more and leaves a passed
binary digit; there the head goes back left and leaves `1010`.

Whether the run from blank tape ever halts is open; nothing here is about that run.  Kernel only.
-/

namespace H2336

open TM

/-- The head in state C on the first cell of `r`; one blank cell, then `l` (nearest cell first), to its left. -/
def cB (l r : Tape) : Config := ⟨cons false l, r, .C⟩
/-- The head in state F on the blank cell between `l` and `r`. -/
def cD (l r : Tape) : Config := ⟨l, cons false r, .F⟩

/-- `c` reaches `d` in at least one step. -/
def Reach (c d : Config) : Prop := ∃ n, 0 < n ∧ steps n c = some d

theorem Reach.trans {a b c : Config} (h₁ : Reach a b) (h₂ : Reach b c) : Reach a c := by
  obtain ⟨m, hm, e₁⟩ := h₁
  obtain ⟨n, _, e₂⟩ := h₂
  exact ⟨m + n, by omega, steps_seq _ e₁ e₂⟩

inductive Digit where
  | b (one : Bool)
  | T
  deriving DecidableEq, Repr

/-- The cells of a digit at rest. -/
def Digit.cells : Digit → List Bool
  | .b false => [true, false, true, false]
  | .b true => [true, false, false, false]
  | .T => [true, false, true]

/-- A word of digits, then the tape `r`. -/
def enc : List Digit → Tape → Tape
  | [], r => r
  | d :: W, r => app d.cells (enc W r)

theorem enc_true (W : List Digit) (r : Tape) : ∃ r', enc W (cons true r) = cons true r' := by
  cases W with
  | nil => exact ⟨r, rfl⟩
  | cons d W => cases d with
    | b o => cases o <;> exact ⟨_, rfl⟩
    | T => exact ⟨_, rfl⟩

/-- The number of the arrival at which the head first gets through the word. -/
def need : List Digit → Nat
  | [] => 1
  | .b false :: W => 2 * need W - 1
  | .b true :: W => 2 * need W
  | .T :: W => (need W + 2) / 3

theorem need_pos (W : List Digit) : 1 ≤ need W := by
  induction W with
  | nil => exact Nat.le_refl 1
  | cons d W ih => cases d with
    | b o => cases o <;> simp only [need] <;> omega
    | T => simp only [need]; omega

/-- The word after `c` arrivals that all came back. -/
def sub : List Digit → Nat → List Digit
  | [], _ => []
  | .b false :: W, c => .b (c % 2 == 1) :: sub W ((c + 1) / 2)
  | .b true :: W, c => .b (c % 2 == 0) :: sub W (c / 2)
  | .T :: W, c => .T :: sub W (3 * c)

/-- The word after one such arrival. -/
def dec (W : List Digit) : List Digit := sub W 1

theorem sub_zero (W : List Digit) : sub W 0 = W := by
  induction W with
  | nil => rfl
  | cons d W ih => cases d with
    | b o => cases o <;> simp [sub, ih]
    | T => simp [sub, ih]

theorem sub_add (W : List Digit) (a b : Nat) : sub (sub W a) b = sub W (a + b) := by
  induction W generalizing a b with
  | nil => rfl
  | cons d W ih =>
    cases d with
    | T => simp only [sub, ih]; congr 2; omega
    | b o =>
      cases o <;> rcases Nat.mod_two_eq_zero_or_one a with ha | ha <;>
        rcases Nat.mod_two_eq_zero_or_one b with hb | hb
      all_goals
        have hab : (a + b) % 2 = (a % 2 + b % 2) % 2 := Nat.add_mod a b 2
        rw [ha, hb] at hab
        simp only [sub, ha, hab, beq_self_eq_true, Nat.reduceAdd, Nat.reduceMod, Nat.reduceBEq, hb, ih]
        congr 2; omega

theorem need_sub (W : List Digit) (c : Nat) (h : c < need W) : need (sub W c) = need W - c := by
  induction W generalizing c with
  | nil => simp only [need] at h ⊢; simp only [sub, need]; omega
  | cons d W ih =>
    cases d with
    | T =>
      simp only [need] at h
      simp only [sub, need, ih (3 * c) (by omega)]; omega
    | b o =>
      cases o <;> simp only [need] at h <;> rcases Nat.mod_two_eq_zero_or_one c with hc | hc
      · simp only [sub, hc]; simp only [need, show ((0 : Nat) == 1) = false from rfl, ih ((c + 1) / 2) (by omega)]; omega
      · simp only [sub, hc]; simp only [need, show ((1 : Nat) == 1) = true from rfl, ih ((c + 1) / 2) (by omega)]; omega
      · simp only [sub, hc]; simp only [need, show ((0 : Nat) == 0) = true from rfl, ih (c / 2) (by omega)]; omega
      · simp only [sub, hc]; simp only [need, show ((1 : Nat) == 0) = false from rfl, ih (c / 2) (by omega)]; omega

/-- An arrival that comes back lowers the word's number by exactly one. -/
theorem need_dec (W : List Digit) (h : 2 ≤ need W) : need (dec W) = need W - 1 := need_sub W 1 h

theorem length_sub (W : List Digit) (c : Nat) : (sub W c).length = W.length := by
  induction W generalizing c with
  | nil => rfl
  | cons d W ih => cases d with
    | b o => cases o <;> simp [sub, ih]
    | T => simp [sub, ih]

/-! ## The moves at one digit -/

/-- The left tape after a passed binary digit. -/
def pb (l : Tape) : Tape := app [true, false, true, false] l
/-- The left tape after a passed `T` in state 1, 2, 3. -/
def p1 (l : Tape) : Tape := app [false, true, false] l
def p2 (l : Tape) : Tape := app [true, true, false] l
def p3 (l : Tape) : Tape := app [true, false, false] l

theorem b0_pass (l r : Tape) : Reach (cB l (app (Digit.b false).cells r)) (cB (pb l) r) := ⟨8, by decide, rfl⟩
theorem b1_turn (l r : Tape) :
    Reach (cB l (app (Digit.b true).cells r)) (cD l (app (Digit.b false).cells r)) := ⟨7, by decide, rfl⟩
theorem b_back (l r : Tape) : Reach (cD (pb l) r) (cD l (app (Digit.b true).cells r)) := ⟨4, by decide, rfl⟩
theorem T_pass (l r : Tape) :
    Reach (cB l (app Digit.T.cells (cons true r))) (cB (p1 l) (cons true r)) := ⟨7, by decide, rfl⟩
theorem T_turn1 (l r : Tape) : Reach (cD (p1 l) r) (cB (p2 l) r) := ⟨3, by decide, rfl⟩
theorem T_turn2 (l r : Tape) : Reach (cD (p2 l) (cons true r)) (cB (p3 l) (cons true r)) := ⟨5, by decide, rfl⟩
theorem T_back (l r : Tape) :
    Reach (cD (p3 l) (cons true r)) (cD l (app Digit.T.cells (cons true r))) := ⟨9, by decide, rfl⟩

/-! ## The digit rule -/

/-- **An arrival at a word of need at least 2 comes back**, and the word becomes `dec W`. -/
theorem arrive (W : List Digit) (h : 2 ≤ need W) (l r : Tape) :
    Reach (cB l (enc W (cons true r))) (cD l (enc (dec W) (cons true r))) := by
  generalize hn : W.length = n
  induction n generalizing W l with
  | zero =>
    cases W with
    | nil => simp [need] at h
    | cons => cases hn
  | succ n ih =>
    cases W with
    | nil => cases hn
    | cons d W =>
      have hl : W.length = n := by simpa using hn
      cases d with
      | b o =>
        cases o with
        | false =>
          simp only [need] at h
          exact ((b0_pass l _).trans (ih W (by omega) _ hl)).trans (b_back l _)
        | true =>
          have e : dec (.b true :: W) = .b false :: W := by simp [dec, sub, sub_zero]
          rw [e]; exact b1_turn l _
      | T =>
        simp only [need] at h
        have e1 := need_sub W 1 (by omega)
        have e2 := need_sub W 2 (by omega)
        have a1 := ih W (by omega) (p1 l) hl
        have a2 := ih (sub W 1) (by omega) (p2 l) (by rw [length_sub, hl])
        have a3 := ih (sub W 2) (by omega) (p3 l) (by rw [length_sub, hl])
        simp only [dec, sub_add] at a1 a2 a3
        show Reach (cB l (app Digit.T.cells (enc W (cons true r))))
          (cD l (app Digit.T.cells (enc (sub W 3) (cons true r))))
        obtain ⟨r0, h0⟩ := enc_true W r
        obtain ⟨r2, h2⟩ := enc_true (sub W 2) r
        obtain ⟨r3, h3⟩ := enc_true (sub W 3) r
        have s1 := T_pass l r0
        have s2 := T_turn2 l r2
        have s3 := T_back l r3
        rw [← h0] at s1; rw [← h2] at s2; rw [← h3] at s3
        exact ((((s1.trans a1).trans (T_turn1 l _)).trans a2).trans s2).trans (a3.trans s3)

/-- `c` arrivals in a row, all coming back, turn `W` into `sub W c`, whose number is `need W - c`. -/
theorem arrive_nth (W : List Digit) (c : Nat) (h : c + 1 < need W) (l r : Tape) :
    Reach (cB l (enc (sub W c) (cons true r))) (cD l (enc (sub W (c + 1)) (cons true r))) := by
  have := arrive (sub W c) (by rw [need_sub W c (by omega)]; omega) l r
  rwa [dec, sub_add] at this

/-- The left tape when the head has got through `W` at the last possible arrival, by recursion on the word. -/
inductive Through : List Digit → Tape → Tape → Prop
  | nil (l) : Through [] l l
  | b0 {W l m} : Through W (pb l) m → Through (.b false :: W) l m
  | T1 {W l m} : need W = 1 → Through W (p1 l) m → Through (.T :: W) l m
  | T2 {W l m} : need W = 2 → Through (sub W 1) (p2 l) m → Through (.T :: W) l m
  | T3 {W l m} : need W = 3 → Through (sub W 2) (p3 l) m → Through (.T :: W) l m

/-- **At need 1 the head gets through the word**, leaving every digit in a known state. -/
theorem through (W : List Digit) (h : need W = 1) (l r : Tape) :
    ∃ m, Through W l m ∧ (W = [] ∨ Reach (cB l (enc W (cons true r))) (cB m (cons true r))) := by
  generalize hn : W.length = n
  induction n generalizing W l with
  | zero =>
    cases W with
    | nil => exact ⟨l, .nil l, .inl rfl⟩
    | cons => cases hn
  | succ n ih =>
    have join : ∀ {V : List Digit} {c : Config} {l' m : Tape}, Reach c (cB l' (enc V (cons true r))) →
        (V = [] ∨ Reach (cB l' (enc V (cons true r))) (cB m (cons true r))) → Through V l' m →
        Reach c (cB m (cons true r)) := by
      intro V c l' m h₁ h₂ h₃
      rcases h₂ with rfl | h₂
      · cases h₃; exact h₁
      · exact h₁.trans h₂
    cases W with
    | nil => cases hn
    | cons d W =>
      have hl : W.length = n := by simpa using hn
      have hp := need_pos W
      cases d with
      | b o =>
        cases o with
        | false =>
          simp only [need] at h
          obtain ⟨m, t, q⟩ := ih W (by omega) (pb l) hl
          exact ⟨m, .b0 t, .inr (join (b0_pass l _) q t)⟩
        | true => simp only [need] at h; omega
      | T =>
        simp only [need] at h
        obtain ⟨r0, h0⟩ := enc_true W r
        have s1 := T_pass l r0
        rw [← h0] at s1
        have hc : need W = 1 ∨ need W = 2 ∨ need W = 3 := by omega
        rcases hc with hc | hc | hc
        · obtain ⟨m, t, q⟩ := ih W hc (p1 l) hl
          exact ⟨m, .T1 hc t, .inr (join s1 q t)⟩
        · have a1 := arrive W (by omega) (p1 l) r
          obtain ⟨m, t, q⟩ := ih (sub W 1) (by rw [need_sub W 1 (by omega)]; omega) (p2 l) (by rw [length_sub, hl])
          exact ⟨m, .T2 hc t, .inr (join ((s1.trans a1).trans (T_turn1 l _)) q t)⟩
        · have a1 := arrive W (by omega) (p1 l) r
          have a2 := arrive_nth W 1 (by omega) (p2 l) r
          obtain ⟨r2, h2⟩ := enc_true (sub W 2) r
          have s2 := T_turn2 l r2
          rw [← h2] at s2
          obtain ⟨m, t, q⟩ := ih (sub W 2) (by rw [need_sub W 2 (by omega)]; omega) (p3 l) (by rw [length_sub, hl])
          exact ⟨m, .T3 hc t, .inr (join ((((s1.trans a1).trans (T_turn1 l _)).trans a2).trans s2) q t)⟩

/-! ## The exchange rule -/

/-- The defect `h` (cells `01`) and the defect `z` (cell `0`) next to the head, on the left. -/
def h (l : Tape) : Tape := app [true, false] l
def z (l : Tape) : Tape := cons false l

/-- `h` moves left through a binary digit, -/
theorem h_b (l r : Tape) : Reach (cD (h (pb l)) r) (cD (h l) (app (Digit.b true).cells r)) := ⟨4, by decide, rfl⟩
/-- and through a `T` in state 1. -/
theorem h_T1 (l r : Tape) :
    Reach (cD (h (p1 l)) (cons true r)) (cD (h l) (app Digit.T.cells (cons true r))) := ⟨9, by decide, rfl⟩
/-- **`T h → z b`**, state 2: -/
theorem h_T2 (l r : Tape) :
    Reach (cD (h (p2 l)) r) (cD (z l) (app (Digit.b false).cells r)) := ⟨16, by decide, rfl⟩
/-- and state 3. -/
theorem h_T3 (l r : Tape) : Reach (cD (h (p3 l)) r) (cD (z l) (app (Digit.b true).cells r)) := ⟨4, by decide, rfl⟩
/-- **`b z → h T`**, with the `T` in state 2. -/
theorem z_b (l r : Tape) : Reach (cD (z (pb l)) r) (cB (p2 (h l)) r) := ⟨3, by decide, rfl⟩
/-- **`T z → b`**, state 1: -/
theorem z_T1 (l r : Tape) : Reach (cD (z (p1 l)) r) (cB (pb l) r) := ⟨3, by decide, rfl⟩
/-- and state 2, in two visits, with the four cells `0111` in between. -/
theorem z_T2 (l r : Tape) : Reach (cD (z (p2 l)) r) (cB (app [true, true, true, false] l) r) := ⟨3, by decide, rfl⟩
theorem z_T2' (l r : Tape) :
    Reach (cD (app [true, true, true, false] l) r) (cB (pb l) r) := ⟨5, by decide, rfl⟩
/-- `T z → z T`, state 3: `z` moves left and the `T` is in state 2. -/
theorem z_T3 (l r : Tape) : Reach (cD (z (p3 l)) r) (cB (p2 (z l)) r) := ⟨3, by decide, rfl⟩

/-- Where the defect is born: past the last cell the head turns on blank tape and a binary digit gives its half. -/
theorem h_born (l : Tape) : Reach (cB (pb l) blank) (cD (h l) (app [true, false, true, false] blank)) :=
  ⟨3, by decide, by
    show some (⟨_, _, _⟩ : Config) = some ⟨_, _, _⟩
    congr 2
    funext n
    match n with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | n + 5 => rfl⟩

/-- Two base-3 digits (states 1 and 3) and the defect become two base-2 digits. -/
theorem TTh (l r : Tape) :
    Reach (cD (h (p3 (p1 l))) r) (cB (pb l) (app (Digit.b true).cells r)) := (h_T3 _ _).trans (z_T1 _ _)

/-- **The halt**: the defect `h` next to the cells `0111`. -/
theorem h_halt (l r : Tape) : Halts trans (cD (h (app [true, true, true, false] l)) r) :=
  ⟨5, _, rfl, rfl⟩

/-! ## How far a halt is -/

/-- The number of digits `1000`, and of digits `T`, in a word. -/
def ones : List Digit → Nat
  | [] => 0
  | .b true :: W => ones W + 1
  | _ :: W => ones W
def threes : List Digit → Nat
  | [] => 0
  | .T :: W => threes W + 1
  | _ :: W => threes W

/-- **A power of 2 against a power of 3**: `need W ≥ 2 ^ ones W / 3 ^ threes W`. -/
theorem need_lower (W : List Digit) : 2 ^ ones W ≤ 3 ^ threes W * need W := by
  induction W with
  | nil => decide
  | cons d W ih =>
    have hp := need_pos W
    cases d with
    | b o =>
      cases o with
      | false => exact Nat.le_trans ih (Nat.mul_le_mul_left _ (by simp only [need]; omega))
      | true =>
        simp only [ones, threes, need, Nat.pow_succ]
        calc 2 ^ ones W * 2 ≤ 3 ^ threes W * need W * 2 := Nat.mul_le_mul_right 2 ih
          _ = 3 ^ threes W * (2 * need W) := by rw [Nat.mul_assoc, Nat.mul_comm (need W) 2]
    | T =>
      simp only [ones, threes, need, Nat.pow_succ]
      calc 2 ^ ones W ≤ 3 ^ threes W * need W := ih
        _ ≤ 3 ^ threes W * (3 * ((need W + 2) / 3)) := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ threes W * 3 * ((need W + 2) / 3) := (Nat.mul_assoc _ _ _).symm

/-- **The cells `0111` are harmless while `3 ^ threes W < 2 ^ ones W` to their right**: the head comes back from its visit
without a new defect, so `h_halt` does not apply. -/
theorem safe (W : List Digit) (hW : 3 ^ threes W < 2 ^ ones W) (l r : Tape) :
    Reach (cD (z (p2 l)) (enc W (cons true r)))
      (cD (app [true, true, true, false] l) (enc (dec W) (cons true r))) := by
  have h2 : 2 ≤ need W := by
    have h := need_lower W
    rcases Nat.lt_or_ge (need W) 2 with h1 | h1
    · have : 3 ^ threes W * need W ≤ 3 ^ threes W * 1 := Nat.mul_le_mul_left _ (by omega)
      omega
    · exact h1
  exact (z_T2 l _).trans (arrive W h2 _ r)

end H2336

import GrownAns

/-!
# A row of digits: 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---

Hand-written.  GrownLevels.lean goes from level to level until no crossing is left.  Here the levels are the digits of a counter that stands on the tape already.  Its blocks are long from the start, so nothing has
to be known about the packets that came before.

* `Step`, `Step.ok`: a digit and the digit behind it, with certificates for the last two words.
* `Digits`: a tape that starts with such digits, with any words and any digits 0 to 3.
* `row_hands`: when the digit in front has become a stock, fewer than `gains l` crossings get through.
-/

namespace H60438

open TM TM.MR

set_option maxRecDepth 100000

/-- From one digit to the next one N: the inert strings between them (each with n + 1 words in front of it), and what the last two words of the first digit become at the digits 0 to 3. -/
structure Step where
  inks : List (List Bool × Nat)
  N : Mark
  c0 : Cell
  c1 : Cell
  c2 : Cell
  c3 : Cell

def inkS : List (List Bool × Nat) → List Bool
  | [] => []
  | (I, n) :: l => U (n + 1) ++ (I ++ inkS l)

theorem inkS_inert : ∀ (l : List (List Bool × Nat)), (l.all fun x => inkOk x.1) = true → Inert (inkS l)
  | [], _ => fun h => h
  | (I, n) :: l, h => fun ht => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have := Trips.ink h.1 n (inkS_inert l h.2 ht)
    simpa only [inkS, ← app_app, app_U] using this

def Cell.gain (c : Cell) : Nat := c.red - c.ex
def Step.gain (s : Step) : Nat := min (min s.c0.gain s.c1.gain) (min s.c2.gain s.c3.gain)
/-- The crossings that the row takes. -/
def gains : List Step → Nat
  | [] => 0
  | s :: l => s.gain + gains l

def Cell.short (c : Cell) : Bool := decide (c.ex ≤ c.red ∧ c.ex ≤ 1000)

/-- M: the marker of the digit in front. -/
def Step.ok (M : Mark) (s : Step) : Bool := M.three && s.N.ok && (s.inks.all fun x => inkOk x.1) && (s.c0.short && s.c1.short && s.c2.short && s.c3.short) &&
  (s.c0.ok (U 2 ++ (M.m0 ++ inkS s.inks)) && s.c1.ok (U 2 ++ (M.m1 ++ inkS s.inks)) && s.c2.ok (U 2 ++ (M.m2 ++ inkS s.inks)) && s.c3.ok (U 2 ++ (M.m3 ++ inkS s.inks)))

def rowOk : Mark → List Step → Prop
  | _, [] => True
  | M, s :: l => s.ok M = true ∧ rowOk s.N l

/-- The tape starts with the digits l, each with B / 2 to A / 2 words.  Behind them it answers C packets. -/
def Digits (A B C : Nat) : List Step → Tape → Prop
  | [], W => Long C W
  | s :: l, W => ∃ u i X, W = app (inkS s.inks) (rep u uL (app (s.N.dig i) X)) ∧ i < 4 ∧ B ≤ 2 * u ∧ 2 * u ≤ A ∧ Digits A B C l X

theorem Digits.long {A B C : Nat} (hB : 3 ≤ B) (hC : 1 ≤ C) : ∀ {l : List Step} {M : Mark} {W : Tape}, rowOk M l → Digits A B C l W → Long C W
  | [], _, _, _, h => h
  | s :: l, _, _, ⟨h1, h2⟩, ⟨u, i, X, e, hi, hu, _, h⟩ => by
    subst e
    simp only [Step.ok, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨-, g2⟩, g3⟩, -⟩, -⟩ := h1
    have own : Own s.N X (2 * u + i % 2) i (rep u uL (app (s.N.dig i) X)) := ⟨u, i, X, 0, rfl, hi, rfl, by omega, rfl⟩
    obtain ⟨Y, h3, -⟩ := own_trips g2 own (Digits.long hB hC h2 h) C (by omega) (by omega)
    exact ⟨_, inkS_inert _ g3 h3⟩

/-- **A row of digits lets crossings through.**  The digit in front of W, with the marker M, has become a stock.  J packets that cross the stock get through if J is smaller than the sum of the gains, if every
block of the row has 10 J0 + 10000 words or more, and if the row can answer enough packets. -/
theorem row_hands {A B C J0 : Nat} (hB : 20 * J0 + 20000 ≤ B) (hA : A + 8 * J0 + 40000 ≤ 8 * C) : ∀ (l : List Step) {M : Mark} {W : Tape} {J : Nat}, rowOk M l → Digits A B C l W → J ≤ J0 → J < gains l →
    Hands M W J C 0
  | [], _, _, _, _, _, _, h => by cases h
  | s :: l, M, W, J, h1, h2, h3, h4 => by
    have hL := h2.long (by omega) (by omega) h1
    obtain ⟨h1, h5⟩ := h1
    obtain ⟨u, i, X, rfl, hi, hu, hu', h2⟩ := h2
    have hL1 := h2.long (by omega) (by omega) h5
    simp only [Step.ok, Bool.and_eq_true] at h1
    obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, f0⟩, k0⟩ := h1
    simp only [gains, Step.gain] at h4
    refine hands_of g1 hL fun d X1 t hd a1 a2 a3 => ?_
    have own : Own s.N X (2 * u + i % 2) i (rep u uL (app (s.N.dig i) X)) := ⟨u, i, X, 0, rfl, hi, rfl, by omega, rfl⟩
    obtain ⟨Y, c1, c2⟩ := own_trips g2 own hL1 t (by omega) (by omega)
    obtain rfl := Trips_det a3 (inkS_inert _ g3 c1)
    have key : ∀ (c : Cell) (m : List Bool), c.ok (U 2 ++ (m ++ inkS s.inks)) = true → c.short = true → s.gain ≤ c.gain → ∃ A B, Ends (app (U 2 ++ m) (app (inkS s.inks) Y)) A ∧ Fars J A B := by
      intro c m d1 d2 d3
      simp only [Cell.short, decide_eq_true_eq] at d2
      simp only [Step.gain, Cell.gain] at d3 h4
      have d4 := Cell.fars d1 g2 c2 hL1 (J := J) (E := 0) (fun d => row_hands hB hA l h5 h2 (by omega) (by omega)) (by omega) (by omega) (by omega)
      rwa [← List.append_assoc, ← app_app] at d4
    match d, hd with
    | 0, _ => exact key s.c0 _ k0.1.1.1 f0.1.1.1 (by simp only [Step.gain]; omega)
    | 1, _ => exact key s.c1 _ k0.1.1.2 f0.1.1.2 (by simp only [Step.gain]; omega)
    | 2, _ => exact key s.c2 _ k0.1.2 f0.1.2 (by simp only [Step.gain]; omega)
    | 3, _ => exact key s.c3 _ k0.2 f0.2 (by simp only [Step.gain]; omega)

/-- It does not matter how many packets came before. -/
theorem Hands.late {M : Mark} {W : Tape} {J C : Nat} (h : Hands M W J C 0) (E : Nat) : Hands M W J C E := fun u i X t a1 a2 a3 a4 a5 a6 =>
  h u i X t a1 a2 a3 (Nat.le_trans (Nat.pow_pos (by omega)) a4) a5 a6

end H60438

#print axioms H60438.row_hands

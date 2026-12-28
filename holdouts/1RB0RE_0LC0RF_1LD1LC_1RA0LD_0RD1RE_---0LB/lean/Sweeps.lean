import TM.WordRuns
import Ends

/-!
# Visits of the left end, and the binary counter

`Visit X X'`: a sweep that enters `X` (whose first cell is 1) from the left comes back and leaves `X'`, whatever lies on the left.  Words `100`, `11100` and
`111100` in front of `X` are passed unchanged (`Visit.tok`).  Behind them a tape `1 (110011)^k 11` counts in binary: `100` is the digit 0, `11100` the digit 1,
and words `111100` between the digits are skipped (`inc`).  `fill` counts from zeros to ones in one go, which takes `2^z - 1` blocks and `5 2^z - z - 5` visits for `z` digits.
-/

namespace H180438

open TM TM.Chunk

set_option maxRecDepth 4000

/-- Four words that a sweep passes unchanged: digit 0, digit 1, the mark between digits, and `1100`. -/
inductive Tok | o | i | m | e
  deriving DecidableEq, Repr

/-- The cells of a word after its first cell, which is a 1. -/
def Tok.body : Tok → List Bool
  | .o => [false, false]
  | .i => [true, true, false, false]
  | .m => [true, true, true, false, false]
  | .e => [true, false, false]

def Tok.cells (t : Tok) : List Bool := true :: t.body

/-- The cells of a word and the next one's first cell while the head is on the right of it, read leftwards. -/
def Tok.back : Tok → List Bool
  | .o => [false, true, false]
  | .i => [false, true, false, true, true]
  | .m => [false, true, false, true, true, true]
  | .e => [false, true, false, true]

/-- The word without its last cell. -/
def Tok.cut : Tok → List Bool
  | .o => [true, false]
  | .i => [true, true, true, false]
  | .m => [true, true, true, true, false]
  | .e => [true, true, false]

theorem eq_cons {X : Tape} (h : X 0 = true) : X = cons true (tail X) := by
  funext n; cases n with
  | zero => exact h
  | succ n => rfl

/-- A sweep into `X` from the left comes back and leaves `X'`. -/
def Visit (X X' : Tape) : Prop :=
  X 0 = true ∧ X' 0 = true ∧ ∀ L : Tape, ReachGe trans ⟨L, tail X, .E⟩ (at' true L (cons true X') .C) 0

theorem tok_right (t : Tok) (L Y : Tape) :
    ReachGe trans ⟨L, app t.body (cons true Y), .E⟩ ⟨app t.back L, Y, .E⟩ 0 := by
  cases t
  · exact ⟨3, by omega, rfl⟩
  · exact ⟨5, by omega, rfl⟩
  · exact ⟨6, by omega, rfl⟩
  · exact ⟨4, by omega, rfl⟩

theorem tok_left (t : Tok) (L Y : Tape) :
    ReachGe trans (at' true (app t.back L) (cons true Y) .C) (at' true L (cons true (app t.cells Y)) .C) 0 := by
  cases t
  · exact ⟨9, by omega, rfl⟩
  · exact ⟨11, by omega, rfl⟩
  · exact ⟨12, by omega, rfl⟩
  · exact ⟨10, by omega, rfl⟩

theorem Visit.tok {X X' : Tape} (t : Tok) (h : Visit X X') : Visit (app t.cells X) (app t.cells X') := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  refine ⟨rfl, rfl, fun L => ?_⟩
  have a := tok_right t L (tail X)
  rw [← eq_cons h₁] at a
  exact ((a.trans trans (h₃ _)).trans trans (tok_left t L X'))

/-! ## Several visits -/

/-- `n` visits. -/
def Visits : Nat → Tape → Tape → Prop
  | 0, X, X' => X = X'
  | n + 1, X, X' => ∃ Y, Visit X Y ∧ Visits n Y X'

theorem Visits.trans {X Y Z : Tape} : ∀ {a b : Nat}, Visits a X Y → Visits b Y Z → Visits (a + b) X Z := by
  intro a
  induction a generalizing X with
  | zero => intro b h g; cases h; rwa [Nat.zero_add]
  | succ a ih =>
    intro b h g
    obtain ⟨W, h₁, h₂⟩ := h
    rw [show a + 1 + b = (a + b) + 1 by omega]
    exact ⟨W, h₁, ih h₂ g⟩

theorem Visits.tok {X X' : Tape} (t : Tok) : ∀ {n : Nat}, Visits n X X' → Visits n (app t.cells X) (app t.cells X') := by
  intro n
  induction n generalizing X with
  | zero => intro h; cases h; rfl
  | succ n ih => intro h; obtain ⟨Y, h₁, h₂⟩ := h; exact ⟨_, h₁.tok t, ih h₂⟩

theorem Visit.once {X X' : Tape} (h : Visit X X') : Visits 1 X X' := ⟨X', h, rfl⟩

theorem Visits.cast {X X' : Tape} {a b : Nat} (h : Visits a X X') (e : a = b) : Visits b X X' := e ▸ h

/-! ## Visits that turn back near the front -/

/-- `10111` in front becomes the digit 0. -/
theorem drain (T : Tape) : Visit (app [true, false, true, true, true] T) (app [true, false, false] T) :=
  ⟨rfl, rfl, fun _ => ⟨9, by omega, rfl⟩⟩

theorem mark (T : Tape) : Visit (app [true, true, true, true, false, true, true, true, true, false] T)
    (app [true, true, true, true, false, false, true, false] T) :=
  ⟨rfl, rfl, fun _ => ⟨15, by omega, rfl⟩⟩

theorem one (t : Tok) (T : Tape) : Visit (app t.cut (app [true, true, true, true, true, true, false, false] T))
    (app t.cells (app Tok.i.cells T)) := by
  cases t
  · exact ⟨rfl, rfl, fun _ => ⟨9, by omega, rfl⟩⟩
  · exact ⟨rfl, rfl, fun _ => ⟨13, by omega, rfl⟩⟩
  · exact ⟨rfl, rfl, fun _ => ⟨15, by omega, rfl⟩⟩
  · exact ⟨rfl, rfl, fun _ => ⟨11, by omega, rfl⟩⟩

/-! ## The right end of the counter -/

def b51 : List Bool := [true, true, true, true, false, false]
def b15 : List Bool := [true, true, false, false, true, true]

/-- `k` blocks: `1 (110011)^k 11`. -/
def fuelT (k : Nat) : Tape := cons true (rep k b15 (app [true, true] blank))

/-- What the sweep back leaves of `k` blocks. -/
def spentT (k : Nat) : Tape := rep k b51 (app [true, true, true] blank)

theorem fuel_turn (k : Nat) (L : Tape) :
    ReachGe trans ⟨L, tail (fuelT (k + 1)), .E⟩ (at' true L (app [false, false] (spentT (k + 1))) .D) 0 := by
  have h := ReachGe.of_steps trans (turn k L)
  have r : app [false, false] (spentT (k + 1)) = cons false (cons false (cons true (cons true (rep (k + 1) b15 (cons true (cons false blank)))))) := by
    have := rep_rotate (k + 1) [true, true] b15 b51 rfl (cons true blank)
    simp only [app_cons, app_nil] at this
    simp only [spentT, app_cons, app_nil, cons_false_blank, this]
  refine (h.trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
  rw [r]; rfl

/-- The last visit of an increment, but one. -/
theorem fin_cut (t : Tok) (k : Nat) : Visit (app t.cells (app Tok.o.cells (spentT (k + 2))))
    (app t.cut (app [true, true, true, true, true, true, false, false] (rep (k + 2) b51 blank))) := by
  cases t
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .o L _) (ReachGe.of_steps trans (fin0 k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .i L _) (ReachGe.of_steps trans (fin1 k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .m L _) (ReachGe.of_steps trans (finM k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .e L _) (ReachGe.of_steps trans (finE k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl

theorem i_fuel (k : Nat) : app Tok.i.cells (rep k b51 blank) = fuelT k := by
  have := rep_rotate k [true, true, false, false] b51 b15 rfl blank
  simp only [app_cons, app_nil, cons_false_blank] at this
  simp only [Tok.cells, Tok.body, fuelT, app_cons, app_nil, this]

/-! ## Rows of digits -/

/-- A row: `true` for a digit, `false` for a mark. -/
abbrev Row := List Bool

/-- The row with digits `t`, in front of `X`. -/
def row (t : Tok) : Row → Tape → Tape
  | [], X => X
  | b :: u, X => app (if b then t else Tok.m).cells (row t u X)

/-- The number of digits. -/
def digits (u : Row) : Nat := u.count true

@[simp] theorem digits_nil : digits [] = 0 := rfl
@[simp] theorem digits_true (u : Row) : digits (true :: u) = digits u + 1 := by simp [digits]
@[simp] theorem digits_false (u : Row) : digits (false :: u) = digits u := by simp [digits]

/-- No two marks side by side. -/
def alt : Row → Bool
  | false :: false :: _ => false
  | _ :: u => alt u
  | [] => true

theorem alt_tail {b : Bool} {u : Row} (h : alt (b :: u) = true) : alt u = true := by
  cases b <;> cases u with
  | nil => rfl
  | cons c u => cases c <;> simp_all [alt]

theorem Visits.row {X X' : Tape} {n : Nat} (t : Tok) (h : Visits n X X') : ∀ u : Row, Visits n (row t u X) (row t u X') := by
  intro u
  induction u with
  | nil => exact h
  | cons b u ih => exact ih.tok _

/-- A right end `G` that a sweep turns into `K`, with the head coming back in state `D`. -/
def Turn (G K : Tape) : Prop :=
  G 0 = true ∧ (∃ r, K = app [true, false] r) ∧
    ∀ L : Tape, ReachGe trans ⟨L, tail G, .E⟩ (at' true L (app [false, false, true, true, true] K) .D) 0

/-- The tape right of the head after the sweep back over a row of ones, without the first two cells. -/
def swept (K : Tape) : Row → Tape
  | [] => app [true, true, true] K
  | true :: u => app [true, true, true, true, false] (swept K u)
  | false :: u => app [false, true, true, true, true, false] (swept K u)

theorem row_zero {G : Tape} (h : G 0 = true) (t : Tok) (u : Row) : row t u G 0 = true := by cases u <;> first | exact h | rfl

theorem sweep {G K : Tape} (g : Turn G K) : ∀ (u : Row) (L : Tape), ReachGe trans ⟨L, tail (row .i u G), .E⟩
    (at' true L (app [false, false] (swept K u)) .D) 0 := by
  intro u
  induction u with
  | nil => intro L; exact g.2.2 L
  | cons b u ih =>
    intro L
    cases b
    · have a := tok_right .m L (tail (row .i u G))
      rw [← eq_cons (row_zero g.1 _ _)] at a
      exact ((a.trans trans (ih _)).trans trans (c₃ := at' true L (app [false, false] (swept K (false :: u))) .D) (b := 0)
        ⟨10, by omega, rfl⟩).mono trans (by omega)
    · have a := tok_right .i L (tail (row .i u G))
      rw [← eq_cons (row_zero g.1 _ _)] at a
      exact ((a.trans trans (ih _)).trans trans (c₃ := at' true L (app [false, false] (swept K (true :: u))) .D) (b := 0)
        ⟨9, by omega, rfl⟩).mono trans (by omega)

/-- What is left behind the new digit 1, before the digits behind it are turned back into zeros one by one. -/
def coded (K : Tape) : Row → Tape
  | [] => K
  | true :: u => app [true, false] (swept K u)
  | false :: u => app Tok.m.cells (coded K u)

theorem coded_zero {G K : Tape} (g : Turn G K) (u : Row) : coded K u 0 = true := by
  obtain ⟨_, ⟨r, rfl⟩, _⟩ := g
  cases u with
  | nil => rfl
  | cons b u => cases b <;> rfl

theorem swept_eq (K : Tape) : ∀ (u : Row), (∀ v, u ≠ false :: v) →
    swept K u = app [true, true, true] (coded K u) := by
  intro u h
  match u, h with
  | [], _ => rfl
  | true :: u, _ => rfl
  | false :: u, h => exact absurd rfl (h u)

theorem not_mark {u : Row} (h : alt (false :: u) = true) : ∀ v, u ≠ false :: v := by
  intro v e; subst e; simp [alt] at h

/-- The first visit of an increment. -/
theorem carry {G K : Tape} (g : Turn G K) (t : Tok) (u : Row) (h : alt u = true) :
    Visit (app t.cells (app Tok.o.cells (row .i u G)))
      (app t.cut (app [true, true, true, true, true, true, false, false] (coded K u))) := by
  refine ⟨rfl, by cases t <;> rfl, fun L => ?_⟩
  have a := (tok_right t L _).trans trans ((tok_right .o _ (tail (row .i u G))))
  rw [← eq_cons (row_zero g.1 _ _)] at a
  have a := a.trans trans (sweep g u _)
  by_cases hm : ∃ v, u = false :: v
  · obtain ⟨v, rfl⟩ := hm
    have e : swept K (false :: v) = app [false, true, true, true, true, false, true, true, true] (coded K v) := by
      simp only [swept, swept_eq K v (not_mark h)]; rfl
    rw [e, eq_cons (coded_zero g v)] at a
    rw [show coded K (false :: v) = app Tok.m.cells (coded K v) from rfl, eq_cons (coded_zero g v)]
    refine (a.trans trans (b := 0) ?_).mono trans (by omega)
    cases t
    · exact ⟨50, by omega, rfl⟩
    · exact ⟨52, by omega, rfl⟩
    · exact ⟨53, by omega, rfl⟩
    · exact ⟨51, by omega, rfl⟩
  · rw [swept_eq K u (fun v e => hm ⟨v, e⟩), eq_cons (coded_zero g u)] at a
    rw [eq_cons (coded_zero g u)]
    refine (a.trans trans (b := 0) ?_).mono trans (by omega)
    cases t
    · exact ⟨32, by omega, rfl⟩
    · exact ⟨34, by omega, rfl⟩
    · exact ⟨35, by omega, rfl⟩
    · exact ⟨33, by omega, rfl⟩

/-- The digits behind the new 1 become zeros. -/
theorem decode {G K : Tape} (hk : Turn G K) : ∀ (n : Nat) (u : Row), u.length ≤ n → alt u = true →
    Visits (digits u) (coded K u) (row .o u K) := by
  intro n
  induction n with
  | zero => intro u hu _; cases u with
    | nil => exact rfl
    | cons b u => simp at hu
  | succ n ih =>
    intro u hu h
    match u, hu, h with
    | [], _, _ => exact rfl
    | false :: u, hu, h => exact ((ih u (by simpa using hu) (alt_tail h)).tok .m).cast (by simp)
    | [true], _, _ => exact (drain K).once.cast (by simp; try omega)
    | true :: true :: u, hu, h =>
      exact ((drain (coded K (true :: u))).once.trans ((ih (true :: u) (by simpa using hu) (alt_tail h)).tok .o)).cast (by simp; try omega)
    | true :: false :: u, hu, h =>
      have g := ih u (by simp at hu ⊢; omega) (alt_tail (alt_tail h))
      have e : swept K u = app [true, true, true] (coded K u) := swept_eq _ u (not_mark (alt_tail h))
      match u, g, e with
      | [], g, e =>
        obtain ⟨_, ⟨r, rfl⟩, _⟩ := hk
        exact (((mark r).once.trans (g.tok .m)).tok .o).cast (by simp; try omega)
      | true :: u, g, e =>
        exact (((mark (swept K u)).once.trans (g.tok .m)).tok .o).cast (by simp; try omega)
      | false :: u, g, e => simp [alt] at h

/-- One increment, up to what is left of the right end. -/
theorem step_up {G K : Tape} (g : Turn G K) (t : Tok) (u : Row) (h : alt u = true) :
    Visits (2 + digits u) (app t.cells (app Tok.o.cells (row .i u G))) (app t.cells (app Tok.i.cells (row .o u K))) :=
  (((carry g t u h).once.trans (one t _).once).trans (((decode g _ u (Nat.le_refl _) h).tok .i).tok t)).cast (by omega)

/-- Visits at the right end that need the word before it, behind a row. -/
theorem behind {X Y : Tape} {n : Nat} (h : ∀ t : Tok, Visits n (app t.cells X) (app t.cells Y)) (d : Tok) :
    ∀ (u : Row) (t : Tok), Visits n (app t.cells (row d u X)) (app t.cells (row d u Y))
  | [], t => h t
  | _ :: u, t => (behind h d u _).tok t

/-- A family of right ends that count: **one increment** turns the last 0 of a row into 1, the ones behind it into 0, and takes one off. -/
def Counter (F : Nat → Tape) : Prop := ∀ (t : Tok) (k : Nat) (u : Row), alt u = true →
  Visits (4 + digits u) (app t.cells (app Tok.o.cells (row .i u (F (k + 1))))) (app t.cells (app Tok.i.cells (row .o u (F k))))

/-- **All increments from zeros to ones at once.** -/
theorem fill {F : Nat → Tape} (c : Counter F) : ∀ (u : Row) (t : Tok) (k : Nat), alt u = true →
    Visits (5 * 2 ^ digits u - digits u - 5) (app t.cells (row .o u (F (k + (2 ^ digits u - 1))))) (app t.cells (row .i u (F k))) := by
  intro u
  induction u with
  | nil => intro t k _; exact rfl
  | cons b u ih =>
    intro t k h
    cases b
    · have := (ih .m k (alt_tail h)).tok t
      simpa [row] using this
    · have a := (ih .o (k + 1 + (2 ^ digits u - 1)) (alt_tail h)).tok t
      have b := c t (k + (2 ^ digits u - 1)) u (alt_tail h)
      have c := (ih .i k (alt_tail h)).tok t
      have p : 0 < 2 ^ digits u := Nat.two_pow_pos _
      have d := digits_true u
      rw [show k + (2 ^ digits u - 1) + 1 = k + 1 + (2 ^ digits u - 1) by omega] at b
      rw [d, Nat.pow_succ, show k + (2 ^ digits u * 2 - 1) = k + 1 + (2 ^ digits u - 1) + (2 ^ digits u - 1) by omega]
      exact ((a.trans b).trans c).cast (by have := Nat.lt_two_pow_self (n := digits u); omega)

/-- The first counter: `1 (110011)^(k+2) 11`. -/
theorem counterA : Counter fun k => fuelT (k + 2) := by
  intro t k u h
  have g : Turn (fuelT (k + 3)) (app Tok.o.cells (spentT (k + 2))) := ⟨rfl, ⟨_, rfl⟩, fun L => fuel_turn (k + 2) L⟩
  have f : ∀ t : Tok, Visits 2 (app t.cells (app Tok.o.cells (spentT (k + 2)))) (app t.cells (fuelT (k + 2))) := fun t => by
    have := (fin_cut t k).once.trans (one t (rep (k + 2) b51 blank)).once
    rw [i_fuel] at this
    exact this
  exact ((step_up g t u h).trans ((behind f .o u .i).tok t)).cast (by omega)

/-! ## The second counter -/

/-- `0`, a mark, `1100`, `k` marks and 111. -/
def fuelB (k : Nat) : Tape := app Tok.o.cells (app Tok.m.cells (app Tok.e.cells (rep k b51 (app [true, true, true] blank))))

/-- Half an increment later. -/
def halfB (k : Nat) : Tape := app Tok.i.cells (app Tok.m.cells (app Tok.e.cells (rep k b51 (app [true, true, true, true] blank))))

theorem pre_cut (t : Tok) (k : Nat) : Visit (app t.cells (fuelB (k + 2)))
    (app t.cut (app [true, true, true, true, true, true, false, false] (app Tok.m.cells (app Tok.e.cells (rep (k + 2) b51 blank))))) := by
  cases t
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .o L _) (ReachGe.of_steps trans (pre0 k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .i L _) (ReachGe.of_steps trans (pre1 k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .m L _) (ReachGe.of_steps trans (preM k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl
  · refine ⟨rfl, rfl, fun L => ?_⟩
    refine ((ReachGe.trans trans (tok_right .e L _) (ReachGe.of_steps trans (preE k L))).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
    simp only [cons_false_blank]; rfl

theorem half (k : Nat) (t : Tok) : Visits 2 (app t.cells (fuelB (k + 2))) (app t.cells (halfB (k + 1))) := by
  have := (pre_cut t k).once.trans (one t _).once
  rw [show k + 2 = k + 1 + 1 from rfl, ← rep_app_comm (k + 1) b51 blank] at this
  simp only [b51, app_cons, app_nil, cons_false_blank] at this
  exact this

theorem turn_half (k : Nat) : Turn (halfB (k + 1)) (fuelB (k + 1)) := by
  refine ⟨rfl, ⟨_, rfl⟩, fun L => ?_⟩
  refine ((ReachGe.of_steps trans (turnB k L)).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
  have := rep_rotate (k + 1) [false] b51 [false, true, true, true, true, false] rfl (app [true, true, true] blank)
  simp only [app_cons, app_nil] at this
  simp only [cons_false_blank, fuelB, Tok.cells, Tok.body, app_cons, app_nil, this]; rfl

/-- The second counter. -/
theorem counterB : Counter fun k => fuelB (k + 1) := fun t k u h =>
  (((behind (half k) .i u .o).tok t).trans (step_up (turn_half k) t u h)).cast (by omega)

/-! ## The pour -/

theorem pour1 (j : Nat) : Visit (rep 3 Tok.o.cells (rep (j + 1) b51 (app [true, true, true, true] blank)))
    (app [true, false, true, true, true] (rep (j + 2) b51 (app [true, true, true, true] blank))) := by
  refine ⟨rfl, rfl, fun L => ?_⟩
  refine ((ReachGe.of_steps trans (pour j L)).trans trans (b := 0) ⟨1, by omega, ?_⟩).mono trans (by omega)
  have := rep_rotate (j + 1) [true] [true, true, true, false, false, true] b51 rfl (app [true, true, true] blank)
  simp only [app_cons, app_nil] at this
  simp only [cons_false_blank, this]; rfl

/-- `n` pours: every second visit two zeros in front of the marks go over into one more mark. -/
theorem pours (c : Nat) : ∀ (n j : Nat), Visits (2 * n) (rep (c + 1 + 2 * n) Tok.o.cells (rep (j + 1) b51 (app [true, true, true, true] blank)))
    (rep (c + 1) Tok.o.cells (rep (j + 1 + n) b51 (app [true, true, true, true] blank))) := by
  have up : ∀ (c n : Nat) {X Y : Tape}, Visits n X Y → Visits n (rep c Tok.o.cells X) (rep c Tok.o.cells Y) := by
    intro c n X Y h
    induction c with
    | zero => exact h
    | succ c ih => exact ih.tok .o
  intro n
  induction n with
  | zero => intro j; exact rfl
  | succ n ih =>
    intro j
    have a := up (c + 2 * n) _ ((pour1 j).once.trans (drain _).once)
    rw [← rep_add] at a
    have e : ∀ X : Tape, rep (c + 2 * n) Tok.o.cells (app [true, false, false] X) = rep (c + 1 + 2 * n) Tok.o.cells X := by
      intro X; rw [show c + 1 + 2 * n = c + 2 * n + 1 by omega]; exact rep_app_comm _ _ _
    rw [e] at a
    have := a.trans (ih (j + 1))
    rw [show c + 2 * n + 3 = c + 1 + 2 * (n + 1) by omega, show j + 1 + 1 + n = j + 1 + (n + 1) by omega] at this
    exact this.cast (by omega)

end H180438

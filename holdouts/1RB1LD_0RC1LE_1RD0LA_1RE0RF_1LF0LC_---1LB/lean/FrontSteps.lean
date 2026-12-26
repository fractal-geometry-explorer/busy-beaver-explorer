import FrontRows0
import FrontRows1
import FrontRows2
import FrontRows3

/-!
# The steps from the other fronts

An arrival is `1^(f+4) FRONT (0,3)^k (2,m) END e` (`VRule.arrival`).  Following the step from the narrow shape, 43 fronts come up
as long as no number is put away (`py/arrivals.py`).  Here all 42 others, for every k and m from a small bound on:

* `like_narrow`: 17 fronts become the narrow shape with `V = m + 10 k + g`, so `rows` gives the next arrival;
* `like_twelve`: 9 fronts become `(0,2) (2,12) (0,3)^r (2,M)` with `r < 4`, where four words (0,3) give 50 ones.  Its 144 cases
  (`FrontRows0` to `FrontRows3`) give the next arrival;
* `put_away`: 16 fronts become `P (0,3)^j Q (0,3)^r (2,M)` with a number `j` of about k/2 or 3k/5 that stays in the front.
  This is the beginning of the step only: the way from there to the next arrival is not proved.

`closed`: every arrival that the first two theorems and `v_rule` lead to has one of the 43 fronts again.  Kernel only.
The lists are written by `py/front_steps.py lean`.
-/

namespace H180047.FrontSteps

open TM CrossRun VRule

local notation "O" => false
local notation "I" => true

/-- `1^(f+4) FRONT (0,3)^k (2,m)` and any tape `R` behind it, head in state F on the leftmost 1. -/
def shape (f : Nat) (ps : List (Nat × Nat)) (k m : Nat) (R : Tape) : Config :=
  ⟨blank, app (ones (f + 4)) (app (word ps) (rep k V (app [O, O, O] (rep (m + 3) [I] R)))), .F⟩

/-- A front changes: `f PS (0,3)^(k+d) (2,m)` becomes `f' PS' (0,3)^(k+a) (2,m+c)` in a run of `n` moves of `CrossRun.run`. -/
structure Move where
  f : Nat
  ps : List (Nat × Nat)
  d : Nat
  n : Nat
  f' : Nat
  ps' : List (Nat × Nat)
  a : Nat
  c : Nat

def toNarrow : List Move := [
  ⟨1, [(1, 3), (0, 1), (0, 2)], 5, 1435, 7, [(0, 2)], 4, 25⟩,
  ⟨1, [(1, 3), (0, 6), (0, 2), (0, 3), (2, 2)], 11, 6451, 7, [(0, 2)], 10, 55⟩,
  ⟨1, [(1, 3), (0, 6), (0, 2), (0, 3), (0, 3), (0, 2)], 7, 3761, 7, [(0, 2)], 9, 35⟩,
  ⟨1, [(1, 3)], 2, 365, 7, [(0, 2)], 1, 10⟩,
  ⟨1, [(3, 2), (0, 3), (0, 1), (0, 3), (0, 3), (2, 2)], 15, 11054, 7, [(0, 2)], 13, 75⟩,
  ⟨1, [(3, 2), (0, 3), (2, 7), (2, 2)], 9, 5577, 7, [(0, 2)], 10, 45⟩,
  ⟨1, [(3, 2), (0, 3), (2, 7)], 9, 4533, 7, [(0, 2)], 8, 45⟩,
  ⟨1, [(3, 2), (0, 3), (0, 3), (0, 2)], 11, 6142, 7, [(0, 2)], 9, 55⟩,
  ⟨1, [(3, 2), (0, 3), (0, 3), (0, 3), (2, 2)], 7, 4171, 7, [(0, 2)], 9, 35⟩,
  ⟨1, [(3, 2), (2, 2), (0, 3), (2, 22)], 12, 9298, 7, [(0, 2)], 14, 60⟩,
  ⟨1, [(3, 2), (2, 2), (2, 22)], 5, 2221, 7, [(0, 2)], 8, 25⟩,
  ⟨1, [(3, 2), (2, 2), (2, 2)], 13, 8149, 7, [(0, 2)], 10, 65⟩,
  ⟨1, [(3, 2), (2, 7), (0, 2), (0, 2), (0, 2)], 7, 3010, 7, [(0, 2)], 8, 35⟩,
  ⟨1, [(3, 2), (2, 7), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)], 8, 3932, 7, [(0, 2)], 10, 40⟩,
  ⟨1, [(3, 2)], 0, 39, 7, [(0, 2)], 0, 0⟩,
  ⟨7, [(0, 2), (0, 3), (2, 7)], 9, 4494, 7, [(0, 2)], 8, 45⟩,
  ⟨7, [(0, 2), (0, 3), (0, 3), (0, 1), (2, 2)], 13, 8238, 7, [(0, 2)], 11, 65⟩]

def toTwelve : List Move := [
  ⟨1, [(1, 3), (0, 3), (2, 2)], 0, 281, 7, [(0, 2), (2, 12)], 0, 0⟩,
  ⟨1, [(1, 3), (0, 6), (0, 2)], 8, 3298, 7, [(0, 2), (2, 12)], 4, 40⟩,
  ⟨1, [(3, 2), (0, 3), (2, 2)], 0, 266, 7, [(0, 2), (2, 12)], 0, 0⟩,
  ⟨1, [(3, 2), (0, 3), (0, 3), (0, 3), (0, 2), (0, 2), (0, 2), (0, 2), (0, 2)], 9, 5804, 7, [(0, 2), (2, 12)], 10, 45⟩,
  ⟨1, [(3, 2), (2, 2), (2, 7)], 6, 3099, 7, [(0, 2), (2, 12)], 5, 30⟩,
  ⟨1, [(3, 2), (2, 2)], 3, 1010, 7, [(0, 2), (2, 12)], 1, 15⟩,
  ⟨7, [(0, 2), (0, 3), (0, 5), (0, 2)], 12, 6695, 7, [(0, 2), (2, 12)], 7, 60⟩,
  ⟨7, [(0, 2), (0, 3), (2, 2), (0, 1), (0, 2), (0, 2), (0, 2)], 11, 6703, 7, [(0, 2), (2, 12)], 9, 55⟩,
  ⟨7, [(0, 2), (0, 3), (0, 3), (2, 7)], 5, 2592, 7, [(0, 2), (2, 12)], 5, 25⟩]

/-- A front that holds a number: `PS (0,3)^(j+i) QS (0,3)^(k+d)` becomes `PS (0,3)^(j+i') QS (0,3)^k`, and m grows by c. -/
structure Loop where
  ps : List (Nat × Nat)
  qs : List (Nat × Nat)
  i : Nat
  i' : Nat
  d : Nat
  n : Nat
  a : Nat
  c : Nat

def loops : List Loop := [
  ⟨[(0, 2)], [(0, 1)], 3, 4, 2, 651, 0, 10⟩,
  ⟨[(0, 2)], [(0, 1), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 3, 4, 2, 1307, 0, 10⟩,
  ⟨[(0, 2)], [(0, 1), (0, 3), (0, 3), (0, 1)], 3, 4, 2, 907, 0, 10⟩,
  ⟨[(0, 2), (2, 2)], [(0, 1)], 3, 9, 10, 6498, 0, 50⟩]

/-- The fronts that put a number away: the move, the loop it leads to, and the first value of the number. -/
def toStack : List (Move × Nat × Nat) := [
  ⟨⟨1, [(1, 3), (0, 6), (0, 2), (0, 3), (2, 2), (2, 2)], 19, 18472, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 4, 95⟩, 1, 4⟩,
  ⟨⟨1, [(1, 3), (0, 6), (0, 2), (2, 2), (2, 2)], 27, 30719, 7, [(0, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 13, 135⟩, 3, 5⟩,
  ⟨⟨1, [(3, 2), (0, 3), (0, 1), (0, 3), (2, 2)], 9, 5136, 7, [(0, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 2, 45⟩, 3, 5⟩,
  ⟨⟨1, [(3, 2), (0, 3), (0, 1), (0, 3), (0, 3), (0, 1)], 6, 2988, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1), (0, 3), (0, 3), (0, 1)], 0, 30⟩, 2, 4⟩,
  ⟨⟨1, [(3, 2), (0, 3), (0, 1)], 6, 2220, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 0, 30⟩, 0, 4⟩,
  ⟨⟨1, [(3, 2), (0, 3), (2, 2), (2, 2)], 13, 8908, 7, [(0, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 4, 65⟩, 3, 5⟩,
  ⟨⟨1, [(3, 2), (0, 3), (0, 3), (2, 2)], 12, 8326, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 6, 60⟩, 0, 4⟩,
  ⟨⟨1, [(3, 2), (0, 3), (0, 3), (0, 3), (0, 1)], 2, 686, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 0, 10⟩, 0, 4⟩,
  ⟨⟨1, [(3, 2), (2, 2), (0, 3), (2, 12)], 23, 23419, 7, [(0, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 11, 115⟩, 3, 5⟩,
  ⟨⟨1, [(3, 2), (2, 2), (0, 3), (2, 2)], 5, 2457, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 2, 25⟩, 0, 4⟩,
  ⟨⟨1, [(3, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 0, 39, 7, [(0, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 0, 0⟩, 3, 5⟩,
  ⟨⟨1, [(3, 2), (2, 2), (2, 10), (0, 2)], 15, 12195, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 9, 75⟩, 0, 4⟩,
  ⟨⟨1, [(3, 2), (2, 7), (0, 2), (0, 2), (0, 2), (0, 2)], 11, 6739, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 6, 55⟩, 0, 4⟩,
  ⟨⟨1, [(3, 2), (2, 7), (2, 2)], 17, 13282, 7, [(0, 2), (2, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 6, 85⟩, 3, 5⟩,
  ⟨⟨7, [(0, 2), (0, 3), (2, 2), (0, 3), (0, 2)], 24, 25855, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 6, 120⟩, 1, 4⟩,
  ⟨⟨7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 1)], 2, 647, 7, [(0, 2), (0, 3), (0, 3), (0, 3), (0, 3), (0, 1)], 0, 10⟩, 0, 4⟩]

/-! ## The moves -/

theorem rep_split (k d : Nat) (s : Tape) : rep (k + d) V s = rep k V (app (copies d V) s) := by
  rw [rep_add, copies_ok]

def Move.check (x : Move) : Bool :=
  goes true false x.n ⟨[], cells (ones (x.f + 4) ++ word x.ps) ++ .k 0 V :: cells (copies x.d V ++ [O, O, O, I, I, I]), .F⟩
    [] (cells (ones (x.f' + 4) ++ word x.ps') ++ .k 0 V :: cells (copies x.a V ++ [O, O, O] ++ ones (x.c + 3))) .F

theorem ones_three (m c : Nat) (R : Tape) : rep (m + c + 3) [I] R = app (ones (c + 3)) (rep m [I] R) := by
  rw [show m + c + 3 = c + 3 + m by omega, rep_add, rep_ones]

theorem three (m : Nat) (R : Tape) : app [O, O, O] (rep (m + 3) [I] R) = app [O, O, O, I, I, I] (rep m [I] R) := by
  rw [show m + 3 = 3 + m by omega, rep_add]; rfl

theorem Move.ok {x : Move} (h : x.check = true) (k m : Nat) (R : Tape) :
    Reach (shape x.f x.ps (k + x.d) m R) (shape x.f' x.ps' (k + x.a) (m + x.c) R) := by
  have g := goes_ok h (fun _ => k) blank (rep m [I] R) (by simp) (by simp)
  simp only [SC.cfg, tp_append, tp_cells, tp, ← app_app] at g
  simpa only [shape, rep_split, ones_three, three, ← app_app] using g

/-- The same for one value of k, when all the words (0,3) are in the front. -/
def endCheck (n : Nat) (ps ps' : List (Nat × Nat)) (c : Nat) : Bool :=
  goes true false n ⟨[], cells (ones 11 ++ word ps ++ [O, O, O, I, I, I]), .F⟩ [] (cells (ones 11 ++ word ps' ++ [O, O, O] ++ ones (c + 3))) .F

theorem end_ok {n ps ps' c} (h : endCheck n ps ps' c = true) (m : Nat) (R : Tape) :
    Reach (shape 7 ps 0 m R) (shape 7 ps' 0 (m + c) R) := by
  have g := goes_ok h (fun _ => 0) blank (rep m [I] R) (by simp) (by simp)
  simp only [SC.cfg, tp_cells, tp, ← app_app] at g
  simpa only [shape, rep_zero, ones_three, three] using g

theorem word_threes (ps : List (Nat × Nat)) (j : Nat) (s : Tape) :
    app (word (ps ++ List.replicate j (0, 3))) s = app (word ps) (rep j V s) := by
  have h : word (List.replicate j (0, 3)) = copies j V := by simp only [word, copies, List.map_replicate]; rfl
  have h2 : word (ps ++ List.replicate j (0, 3)) = word ps ++ word (List.replicate j (0, 3)) := by simp [word]
  rw [h2, h, ← app_app, copies_ok]

/-! ## The front (0,2) (2,12): four words (0,3) become 50 ones -/

abbrev twelve : List (Nat × Nat) := [(0, 2), (2, 12)]

theorem twelve_step (k m : Nat) (R : Tape) : Reach (shape 7 twelve (k + 4) m R) (shape 7 twelve k (m + 50) R) := by
  by_cases hk : 6 ≤ k
  · have h : Move.check ⟨7, twelve, 10, 5118, 7, twelve, 6, 50⟩ = true := by decide +kernel
    have g := Move.ok h (k - 6) m R
    simpa only [show k - 6 + 10 = k + 4 by omega, show k - 6 + 6 = k by omega] using g
  · have h : ∀ r < 6, endCheck (2698 + 400 * r) (twelve ++ List.replicate (r + 4) (0, 3)) (twelve ++ List.replicate r (0, 3)) 50 = true := by
      decide +kernel
    have g := end_ok (h k (by omega)) m R
    simpa only [shape, word_threes, rep_zero] using g

theorem twelve_all (R : Tape) : ∀ q r m, Reach (shape 7 twelve (4 * q + r) m R) (shape 7 twelve r (m + 50 * q) R)
  | 0, r, m => by simpa using Reach.refl _
  | q + 1, r, m => by
    have h := twelve_step (4 * q + r) m R
    have h2 := twelve_all R q r (m + 50)
    rw [show 4 * q + r + 4 = 4 * (q + 1) + r by omega] at h
    rw [show m + 50 + 50 * q = m + 50 * (q + 1) by omega] at h2
    exact h.trans h2

/-! ## The number that is put away -/

/-- `1^11 PS (0,3)^j QS (0,3)^k (2,m)` and any tape behind it. -/
def stack (ps : List (Nat × Nat)) (j : Nat) (qs : List (Nat × Nat)) (k m : Nat) (R : Tape) : Config :=
  ⟨blank, app (ones 11) (app (word ps) (rep j V (app (word qs) (rep k V (app [O, O, O] (rep (m + 3) [I] R)))))), .F⟩

def Loop.check (x : Loop) : Bool :=
  goes true false x.n ⟨[], cells (ones 11 ++ word x.ps) ++ .k 1 V :: cells (copies x.i V ++ word x.qs) ++ .k 0 V ::
      cells (copies x.d V ++ [O, O, O, I, I, I]), .F⟩
    [] (cells (ones 11 ++ word x.ps) ++ .k 1 V :: cells (copies x.i' V ++ word x.qs) ++ .k 0 V ::
      cells (copies x.a V ++ [O, O, O] ++ ones (x.c + 3))) .F

theorem Loop.ok {x : Loop} (h : x.check = true) (j k m : Nat) (R : Tape) :
    Reach (stack x.ps (j + x.i) x.qs (k + x.d) m R) (stack x.ps (j + x.i') x.qs (k + x.a) (m + x.c) R) := by
  have g := goes_ok h (fun i => if i = 0 then k else j) blank (rep m [I] R) (by simp) (by simp)
  simp only [SC.cfg, tp_append, tp_cells, tp, ← app_app, ite_true, Nat.one_ne_zero, ite_false] at g
  simpa only [stack, rep_split, ones_three, three, ← app_app] using g

theorem loops_ok : loops.all (fun x => x.check && x.a == 0) = true := by decide +kernel

theorem Loop.all {x : Loop} (hx : x ∈ loops) (R : Tape) : ∀ q j r m,
    Reach (stack x.ps (j + x.i) x.qs (x.d * q + r) m R) (stack x.ps (j + (x.i' - x.i) * q + x.i) x.qs r (m + x.c * q) R) := by
  have h := List.all_eq_true.1 loops_ok x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  have hi : ∀ x ∈ loops, x.i ≤ x.i' := by decide
  have hi := hi x hx
  intro q
  induction q with
  | zero => intro j r m; simpa using Reach.refl _
  | succ q ih =>
    intro j r m
    have g := Loop.ok h.1 j (x.d * q + r) m R
    have g2 := ih (j + (x.i' - x.i)) r (m + x.c)
    rw [h.2, show x.d * q + r + x.d = x.d * (q + 1) + r by rw [Nat.mul_succ]; omega, Nat.add_zero,
      show j + x.i' = j + (x.i' - x.i) + x.i by omega] at g
    rw [show j + (x.i' - x.i) + (x.i' - x.i) * q = j + (x.i' - x.i) * (q + 1) by rw [Nat.mul_succ]; omega,
      show m + x.c + x.c * q = m + x.c * (q + 1) by rw [Nat.mul_succ]; omega] at g2
    exact g.trans g2

/-! ## The theorems -/

theorem arrival_eq (f ps k m e) : arrival f ps k m e = shape f ps k m (app (word (END e)) blank) := rfl

def okN (x : Move) : Bool := x.check && x.f' == 7 && x.ps' == [(0, 2)] && decide (10 * x.d ≤ x.c + 10 * x.a)
theorem toNarrow_0 : ((toNarrow.drop 0).take 6).all okN = true := by decide +kernel
theorem toNarrow_1 : ((toNarrow.drop 6).take 6).all okN = true := by decide +kernel
theorem toNarrow_2 : ((toNarrow.drop 12).take 6).all okN = true := by decide +kernel
theorem toNarrow_ok : ∀ x ∈ toNarrow, okN x = true :=
  all_pieces 6 3 (fun | 0, _ => toNarrow_0 | 1, _ => toNarrow_1 | 2, _ => toNarrow_2 | i + 3, h => by omega) (by decide)

/-- What a front adds to V. -/
def Move.gain (x : Move) : Nat := x.c + 10 * x.a - 10 * x.d

/-- **Seventeen fronts act like the narrow shape**, with V larger by `x.gain`. -/
theorem like_narrow {x : Move} (hx : x ∈ toNarrow) {e k m : Nat} (he : e < 3) (hk : x.d ≤ k) (hV : 132 ≤ m + 10 * k + x.gain) :
    ∃ y ∈ rows, y.e = e ∧ y.r = (m + 10 * k + x.gain) % 12 ∧ ∃ t, 0 < t ∧ steps t (arrival x.f x.ps k m e) =
      some (arrival y.f y.front ((m + 10 * k + x.gain) / 12 - 11 + y.a) (5 * ((m + 10 * k + x.gain) / 12 - 11) + y.b) ((e + 1) % 3)) := by
  have h := toNarrow_ok x hx
  simp only [okN, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h, hf⟩, hp⟩, hg⟩ := h
  have g := Move.ok h (k - x.d) m (app (word (END e)) blank)
  rw [hf, hp, Nat.sub_add_cancel hk] at g
  have hv : m + x.c + 10 * (k - x.d + x.a) = m + 10 * k + x.gain := by unfold Move.gain; omega
  obtain ⟨y, hy, h1, h2, t, ht, h3⟩ := v_rule (k := k - x.d + x.a) (m := m + x.c) he (by omega)
  rw [hv] at h2 h3
  obtain ⟨u, hu⟩ := g
  exact ⟨y, hy, h1, h2, u + t, by omega, steps_seq _ hu h3⟩

/-- The rows behind `(0,2) (2,12) (0,3)^q`. -/
def rowsT : Nat → List Row
  | 0 => FrontRows0.rows
  | 1 => FrontRows1.rows
  | 2 => FrontRows2.rows
  | _ => FrontRows3.rows

theorem rowsT_check : ∀ q < 4, ∀ x ∈ rowsT q, x.check (twelve ++ List.replicate q (0, 3)) 156 = true
  | 0, _ => FrontRows0.check
  | 1, _ => FrontRows1.check
  | 2, _ => FrontRows2.check
  | 3, _ => FrontRows3.check
  | q + 4, h => by omega

theorem rowsT_all : ∀ q < 4, ∀ e < 3, ∀ r < 12, ∃ x ∈ rowsT q, x.e = e ∧ x.r = r := by decide +kernel

theorem toTwelve_ok : toTwelve.all (fun x => x.check && x.f' == 7 && x.ps' == twelve) = true := by
  decide +kernel

/-- **Nine fronts turn every four words (0,3) into 50 ones**: with `K = k - x.d + x.a` and `M = m + x.c + 50 (K / 4)`, the end,
`K % 4` and `M % 12` say what the next arrival is. -/
theorem like_twelve {x : Move} (hx : x ∈ toTwelve) {e k m K M : Nat} (he : e < 3) (hk : x.d ≤ k)
    (hK : K = k - x.d + x.a) (hM : M = m + x.c + 50 * (K / 4)) (hV : 156 ≤ M) :
    ∃ y ∈ rowsT (K % 4), y.e = e ∧ y.r = M % 12 ∧ Reach (arrival x.f x.ps k m e)
      (arrival y.f y.front (M / 12 - 13 + y.a) (5 * (M / 12 - 13) + y.b) ((e + 1) % 3)) := by
  have h := List.all_eq_true.1 toTwelve_ok x hx
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h, hf⟩, hp⟩ := h
  have g := Move.ok h (k - x.d) m (app (word (END e)) blank)
  rw [hf, hp, Nat.sub_add_cancel hk, ← hK] at g
  have g2 := twelve_all (app (word (END e)) blank) (K / 4) (K % 4) (m + x.c)
  rw [Nat.div_add_mod, ← hM] at g2
  obtain ⟨y, hy, rfl, hr⟩ := rowsT_all (K % 4) (Nat.mod_lt _ (by omega)) e he (M % 12) (Nat.mod_lt _ (by omega))
  refine ⟨y, hy, rfl, hr, g.trans (g2.trans ?_)⟩
  have g3 := Row.ok (rowsT_check (K % 4) (Nat.mod_lt _ (by omega)) y hy) (M / 12 - 13)
  rw [show 12 * (M / 12 - 13) + 156 + y.r = M by omega] at g3
  simpa only [arrival_eq, shape, word_threes, rep_zero] using g3

def okS (x : Move × Nat × Nat) : Bool := x.1.check && x.1.f' == 7 && match loops[x.2.1]? with
    | some l => decide (l.i ≤ x.2.2) && x.1.ps' == l.ps ++ List.replicate x.2.2 (0, 3) ++ l.qs
    | none => false
theorem toStack_0 : ((toStack.drop 0).take 2).all okS = true := by decide +kernel
theorem toStack_1 : ((toStack.drop 2).take 2).all okS = true := by decide +kernel
theorem toStack_2 : ((toStack.drop 4).take 2).all okS = true := by decide +kernel
theorem toStack_3 : ((toStack.drop 6).take 2).all okS = true := by decide +kernel
theorem toStack_4 : ((toStack.drop 8).take 2).all okS = true := by decide +kernel
theorem toStack_5 : ((toStack.drop 10).take 2).all okS = true := by decide +kernel
theorem toStack_6 : ((toStack.drop 12).take 2).all okS = true := by decide +kernel
theorem toStack_7 : ((toStack.drop 14).take 2).all okS = true := by decide +kernel
theorem toStack_ok : ∀ x ∈ toStack, okS x = true :=
  all_pieces 2 8 (fun
    | 0, _ => toStack_0 | 1, _ => toStack_1 | 2, _ => toStack_2 | 3, _ => toStack_3 | 4, _ => toStack_4 | 5, _ => toStack_5
    | 6, _ => toStack_6 | 7, _ => toStack_7 | i + 8, h => by omega) (by decide)

/-- **Sixteen fronts put a number away**: the words (0,3) in front of the long block run out (up to a rest `r < l.d`), and
`l.i' - l.i` new ones for every `l.d` of them stand further left.  Whatever stands behind the long block. -/
theorem put_away {x : Move × Nat × Nat} (hx : x ∈ toStack) {k : Nat} (hk : x.1.d ≤ k) (m : Nat) (R : Tape) :
    ∃ l ∈ loops, l.i ≤ x.2.2 ∧ ∀ q r, k - x.1.d + x.1.a = l.d * q + r →
      Reach (shape x.1.f x.1.ps k m R) (stack l.ps (x.2.2 + (l.i' - l.i) * q) l.qs r (m + x.1.c + l.c * q) R) := by
  have h := toStack_ok x hx
  simp only [okS, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h, hf⟩, h2⟩ := h
  split at h2
  case h_2 => simp at h2
  case h_1 l hl =>
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h2
  obtain ⟨hi, hp⟩ := h2
  have hl := List.mem_of_getElem? hl
  refine ⟨l, hl, hi, fun q r hq => ?_⟩
  have g := Move.ok h (k - x.1.d) m R
  rw [hf, hp, Nat.sub_add_cancel hk, hq] at g
  have g2 := Loop.all hl R q (x.2.2 - l.i) r (m + x.1.c)
  rw [Nat.sub_add_cancel hi, show x.2.2 - l.i + (l.i' - l.i) * q + l.i = x.2.2 + (l.i' - l.i) * q by omega] at g2
  refine .trans ?_ g2
  have e : ∀ s, app (word (l.ps ++ List.replicate x.2.2 (0, 3) ++ l.qs)) s = app (word l.ps) (rep x.2.2 V (app (word l.qs) s)) := fun s => by
    rw [← word_threes, app_app]; congr 1; simp [word]
  simpa only [shape, stack, e] using g

/-! ## The 43 fronts -/

def fronts : List (Nat × List (Nat × Nat)) :=
  (7, [(0, 2)]) :: (toNarrow.map (fun x => (x.f, x.ps)) ++ toTwelve.map (fun x => (x.f, x.ps)) ++ toStack.map (fun x => (x.1.f, x.1.ps)))

theorem fronts_43 : fronts.length = 43 ∧ fronts.Nodup := by decide +kernel

/-- **From the narrow shape and the 26 fronts of the first two kinds the next arrival has one of the 43 fronts.** -/
theorem closed : (∀ y ∈ rows, (y.f, y.front) ∈ fronts) ∧ ∀ q < 4, ∀ y ∈ rowsT q, (y.f, y.front) ∈ fronts := by decide +kernel

#print axioms like_narrow
#print axioms like_twelve
#print axioms put_away
#print axioms closed

end H180047.FrontSteps

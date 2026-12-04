import Machine
import EvRules
import TM.MapOrbit

/-!
# 1RB1RF_1LC1LB_1RD1LD_1RE0RA_---0LB_0LF0RC: visits that eat the front of the run list

Read the tape at a visit of the left end (state D on the cell left of the first run, blank tape to the left) as the
list of its runs of 1s.  `Y x y X` is such a visit with the runs `3 2^x 3^y` first and the tape `X` after them
(`X` starts with the 0 in front of the next run); `Y4 y X` the same with the runs `4 3^y`.

A visit that finds a run of `r + 4 ≥ 4` after the 2s and 3s takes 4 from it and adds a 2 in front and a 3 behind
(`grow3`, `grow4`); one that finds a run 1 and then a run `M + 1` merges them into `M + 3` and adds a 2 in front
(`mark3`, `mark4`).  Iterated: `grows` eats a run `4m` in m visits, `eats` walks a run 1 through q runs of 3 (two
visits each), `pairs` eats `(1 3)^(2j)` in 3j visits.  `halt3`: with nothing after the 2s and 3s the machine halts.

Written by hand on top of the generated `EvRules.lean`; kernel only.
-/

namespace H279

open TM

/-- `0^inf D> 0 111 (011)^x (0111)^y X`: the runs `3 2^x 3^y`, then `X`. -/
def Y (x y : Nat) (X : Tape) : Config :=
  ⟨blank, cons false (cons true (cons true (cons true (rep x [false, true, true] (rep y [false, true, true, true] X))))),
    .D⟩

/-- `0^inf D> 0 1111 (0111)^y X`: the runs `4 3^y`, then `X`. -/
def Y4 (y : Nat) (X : Tape) : Config :=
  ⟨blank, cons false (cons true (cons true (cons true (cons true (rep y [false, true, true, true] X))))), .D⟩

abbrev Plus' := TM.Plus trans
abbrev Star' := TM.Star trans

theorem grow3 (x y : Nat) (X : Tape) :
    Plus' (Y x y (cons false (cons true (cons true (cons true (cons true X)))))) (Y (x + 1) (y + 1) (cons false X)) :=
  plus_of (v_grow3 x y X) (by unfold Y; cfg_rfl) (by unfold Y; cfg_rfl)

theorem grow4 (y : Nat) (X : Tape) :
    Plus' (Y4 y (cons false (cons true (cons true (cons true (cons true X)))))) (Y 0 (y + 2) (cons false X)) :=
  plus_of (v_grow4 y X) (by unfold Y4; cfg_rfl) (by unfold Y; cfg_rfl)

theorem mark3 (x y : Nat) (X : Tape) :
    Plus' (Y x y (cons false (cons true (cons false (cons true X)))))
      (Y (x + 1) y (cons false (cons true (cons true (cons true X))))) :=
  plus_of (v_mark3 x y X) (by unfold Y; cfg_rfl) (by unfold Y; cfg_rfl)

theorem mark4 (y : Nat) (X : Tape) :
    Plus' (Y4 y (cons false (cons true (cons false (cons true X)))))
      (Y 0 (y + 1) (cons false (cons true (cons true (cons true X))))) :=
  plus_of (v_mark4 y X) (by unfold Y4; cfg_rfl) (by unfold Y; cfg_rfl)

theorem halt3 (x y : Nat) : TM.Halts trans (Y x y blank) :=
  halts_at (v_halt3 x y) (by unfold Y; cfg_rfl) rfl

/-- A run of `4m` ones, as m copies of `1111`. -/
abbrev four (m : Nat) (X : Tape) : Tape := rep m [true, true, true, true] X

theorem grows (m : Nat) : ∀ (x y : Nat) (X : Tape),
    Star' (Y x y (cons false (four m X))) (Y (x + m) (y + m) (cons false X)) := by
  induction m with
  | zero => intro x y X; exact Star.refl _
  | succ m ih =>
    intro x y X
    have h1 := grow3 x y (four m X)
    have h2 := ih (x + 1) (y + 1) X
    rw [show x + 1 + m = x + (m + 1) by omega, show y + 1 + m = y + (m + 1) by omega] at h2
    exact (Plus.trans_star h1 h2).star

/-- A run 1 walks through q runs of 3: `1 3^q S` becomes `3^q 1 S` in front of 2q more 2s. -/
theorem eats (q : Nat) : ∀ (x y : Nat) (X : Tape),
    Star' (Y x y (cons false (cons true (rep q [false, true, true, true] X))))
      (Y (x + 2 * q) (y + q) (cons false (cons true X))) := by
  induction q with
  | zero => intro x y X; exact Star.refl _
  | succ q ih =>
    intro x y X
    have h1 := mark3 x y (cons true (cons true (rep q [false, true, true, true] X)))
    have h2 := grow3 (x + 1) y (cons true (rep q [false, true, true, true] X))
    have h3 := ih (x + 1 + 1) (y + 1) X
    rw [show x + 1 + 1 + 2 * q = x + 2 * (q + 1) by omega, show y + 1 + q = y + (q + 1) by omega] at h3
    have e1 : Y x y (cons false (cons true (rep (q + 1) [false, true, true, true] X))) =
        Y x y (cons false (cons true (cons false (cons true (cons true (cons true (rep q [false, true, true, true] X))))))) := by
      unfold Y; cfg_rfl
    rw [e1]
    exact ((Plus.trans h1 h2).trans_star h3).star

/-- `(1 3)^(2j)` is eaten in 3j visits. -/
theorem pairs (j : Nat) : ∀ (x y : Nat) (X : Tape),
    Star' (Y x y (rep (2 * j) [false, true, false, true, true, true] X)) (Y (x + 3 * j) (y + 3 * j) X) := by
  induction j with
  | zero => intro x y X; exact Star.refl _
  | succ j ih =>
    intro x y X
    have h1 := mark3 x y (app [true, true, false, true, false, true, true, true]
      (rep (2 * j) [false, true, false, true, true, true] X))
    have h2 := grow3 (x + 1) y (app [true, false, true, false, true, true, true]
      (rep (2 * j) [false, true, false, true, true, true] X))
    have h3 := mark3 (x + 1 + 1) (y + 1) (app [false, true, true, true]
      (rep (2 * j) [false, true, false, true, true, true] X))
    have h4 := ih (x + 1 + 1 + 1) (y + 1 + 2) X
    rw [show x + 1 + 1 + 1 + 3 * j = x + 3 * (j + 1) by omega,
      show y + 1 + 2 + 3 * j = y + 3 * (j + 1) by omega] at h4
    have e1 : Y x y (rep (2 * (j + 1)) [false, true, false, true, true, true] X) =
        Y x y (cons false (cons true (cons false (cons true (app [true, true, false, true, false, true, true, true]
          (rep (2 * j) [false, true, false, true, true, true] X)))))) := by
      unfold Y; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; cfg_rfl
    have e2 : Y (x + 1) y (cons false (cons true (cons true (cons true (app [true, true, false, true, false, true, true,
        true] (rep (2 * j) [false, true, false, true, true, true] X)))))) =
        Y (x + 1) y (cons false (cons true (cons true (cons true (cons true (app [true, false, true, false, true, true,
          true] (rep (2 * j) [false, true, false, true, true, true] X))))))) := by
      simp only [app_cons, app_nil]
    have e3 : Y (x + 1 + 1) (y + 1) (cons false (app [true, false, true, false, true, true, true]
        (rep (2 * j) [false, true, false, true, true, true] X))) =
        Y (x + 1 + 1) (y + 1) (cons false (cons true (cons false (cons true (app [false, true, true, true]
          (rep (2 * j) [false, true, false, true, true, true] X)))))) := by
      simp only [app_cons, app_nil]
    have e4 : Y (x + 1 + 1 + 1) (y + 1) (cons false (cons true (cons true (cons true (app [false, true, true, true]
        (rep (2 * j) [false, true, false, true, true, true] X)))))) =
        Y (x + 1 + 1 + 1) (y + 1 + 2) (rep (2 * j) [false, true, false, true, true, true] X) := by
      unfold Y; cfg_rfl
    rw [e1]
    rw [e2] at h1
    rw [e3] at h2
    rw [e4] at h3
    exact (((Plus.trans h1 h2).trans h3).trans_star h4).star

theorem ones_four (m : Nat) (Z : Tape) : rep (4 * m) [true] Z = rep m [true, true, true, true] Z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [show 4 * (m + 1) = 4 * m + 1 + 1 + 1 + 1 by omega]; simp only [rep_succ, ih]; rfl

/-- A run `v = 4m + c` as m copies of 1111 and then c ones. -/
theorem run4e {v : Nat} (m c : Nat) (h : v = 4 * m + c) (Z : Tape) :
    rep v [true] Z = rep m [true, true, true, true] (rep c [true] Z) := by
  subst h; rw [rep_add, ones_four]

theorem grows4 (m y : Nat) (X : Tape) :
    Star' (Y4 y (cons false (four (m + 1) X))) (Y m (y + m + 2) (cons false X)) := by
  have h1 := grow4 y (four m X)
  have h2 := grows m 0 (y + 2) X
  rw [show 0 + m = m by omega, show y + 2 + m = y + m + 2 by omega] at h2
  exact (Plus.trans_star h1 h2).star

theorem eats4 (q y : Nat) (X : Tape) :
    Star' (Y4 y (cons false (cons true (rep (q + 1) [false, true, true, true] X))))
      (Y (2 * q + 1) (y + q + 2) (cons false (cons true X))) := by
  have h1 := mark4 y (cons true (cons true (rep q [false, true, true, true] X)))
  have h2 := grow3 0 (y + 1) (cons true (rep q [false, true, true, true] X))
  have h3 := eats q (0 + 1) (y + 1 + 1) X
  rw [show 0 + 1 + 2 * q = 2 * q + 1 by omega, show y + 1 + 1 + q = y + q + 2 by omega] at h3
  have e1 : Y4 y (cons false (cons true (rep (q + 1) [false, true, true, true] X))) =
      Y4 y (cons false (cons true (cons false (cons true (cons true (cons true (rep q [false, true, true, true] X))))))) := by
    unfold Y4; cfg_rfl
  rw [e1]
  exact ((Plus.trans h1 h2).trans_star h3).star

theorem pairs4 (j y : Nat) (X : Tape) :
    Star' (Y4 y (rep (2 * (j + 1)) [false, true, false, true, true, true] X)) (Y (3 * j + 2) (y + 3 * j + 4) X) := by
  have h1 := mark4 y (app [true, true, false, true, false, true, true, true]
    (rep (2 * j) [false, true, false, true, true, true] X))
  have h2 := grow3 0 (y + 1) (app [true, false, true, false, true, true, true]
    (rep (2 * j) [false, true, false, true, true, true] X))
  have h3 := mark3 (0 + 1) (y + 1 + 1) (app [false, true, true, true]
    (rep (2 * j) [false, true, false, true, true, true] X))
  have h4 := pairs j (0 + 1 + 1) (y + 1 + 1 + 2) X
  rw [show 0 + 1 + 1 + 3 * j = 3 * j + 2 by omega, show y + 1 + 1 + 2 + 3 * j = y + 3 * j + 4 by omega] at h4
  have e1 : Y4 y (rep (2 * (j + 1)) [false, true, false, true, true, true] X) =
      Y4 y (cons false (cons true (cons false (cons true (app [true, true, false, true, false, true, true, true]
        (rep (2 * j) [false, true, false, true, true, true] X)))))) := by
    unfold Y4; rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega]; cfg_rfl
  have e2 : Y 0 (y + 1) (cons false (cons true (cons true (cons true (app [true, true, false, true, false, true, true,
      true] (rep (2 * j) [false, true, false, true, true, true] X)))))) =
      Y 0 (y + 1) (cons false (cons true (cons true (cons true (cons true (app [true, false, true, false, true, true,
        true] (rep (2 * j) [false, true, false, true, true, true] X))))))) := by
    simp only [app_cons, app_nil]
  have e3 : Y (0 + 1) (y + 1 + 1) (cons false (app [true, false, true, false, true, true, true]
      (rep (2 * j) [false, true, false, true, true, true] X))) =
      Y (0 + 1) (y + 1 + 1) (cons false (cons true (cons false (cons true (app [false, true, true, true]
        (rep (2 * j) [false, true, false, true, true, true] X)))))) := by
    simp only [app_cons, app_nil]
  have e4 : Y (0 + 1 + 1) (y + 1 + 1) (cons false (cons true (cons true (cons true (app [false, true, true, true]
      (rep (2 * j) [false, true, false, true, true, true] X)))))) =
      Y (0 + 1 + 1) (y + 1 + 1 + 2) (rep (2 * j) [false, true, false, true, true, true] X) := by
    unfold Y; cfg_rfl
  rw [e1]
  rw [e2] at h1
  rw [e3] at h2
  rw [e4] at h3
  exact (((Plus.trans h1 h2).trans h3).trans_star h4).star

/-- Two configurations reached one from the other, up to equal start and end. -/
theorem plus_eq {a a' b b' : Config} (h : Plus' a b) (e₁ : a' = a) (e₂ : b = b') : Plus' a' b' := by
  subst e₁ e₂; exact h
theorem star_eq {a a' b b' : Config} (h : Star' a b) (e₁ : a' = a) (e₂ : b = b') : Star' a' b' := by
  subst e₁ e₂; exact h

/-! Doubled words (the symbolic runs split a count by parity). -/
theorem d2 (n : Nat) (s : Tape) : rep n [false, true, true, false, true, true] s = rep (2 * n) [false, true, true] s :=
  (rep_double n [false, true, true] s).symm
theorem d3 (n : Nat) (s : Tape) :
    rep n [false, true, true, true, false, true, true, true] s = rep (2 * n) [false, true, true, true] s :=
  (rep_double n [false, true, true, true] s).symm
/-! A normal form for tapes of runs, for the equations between the end of one step and the start of the next: first
every repeat gives up the copies its count has beyond a sum of products (`rep_succ_far`), then the words are turned
to start with their 0 and the loose copies next to a repeat go back into it; the counts left are compared by
`omega`. -/
theorem rotF3 (n : Nat) (s : Tape) : cons false (rep n [true, true, false] s) = rep n [false, true, true] (cons false s) :=
  rep_rot3 n false true true s
theorem rotF4 (n : Nat) (s : Tape) :
    cons false (rep n [true, true, true, false] s) = rep n [false, true, true, true] (cons false s) :=
  rep_rot4 n false true true true s
theorem ab1f (n : Nat) (s : Tape) : cons true (rep n [true] s) = rep (n + 1) [true] s := rfl
theorem ab3f (n : Nat) (s : Tape) :
    cons false (cons true (cons true (rep n [false, true, true] s))) = rep (n + 1) [false, true, true] s := rfl
theorem ab4f (n : Nat) (s : Tape) :
    cons false (cons true (cons true (cons true (rep n [false, true, true, true] s)))) =
      rep (n + 1) [false, true, true, true] s := rfl
theorem ab1b (n : Nat) (s : Tape) : rep n [true] (cons true s) = rep (n + 1) [true] s := rep_app_comm n [true] s
theorem ab3b (n : Nat) (s : Tape) :
    rep n [false, true, true] (cons false (cons true (cons true s))) = rep (n + 1) [false, true, true] s :=
  rep_app_comm n [false, true, true] s
theorem ab4b (n : Nat) (s : Tape) :
    rep n [false, true, true, true] (cons false (cons true (cons true (cons true s)))) =
      rep (n + 1) [false, true, true, true] s :=
  rep_app_comm n [false, true, true, true] s
theorem d2r (n : Nat) (s : Tape) : rep n [true, true, false, true, true, false] s = rep (2 * n) [true, true, false] s :=
  (rep_double n [true, true, false] s).symm
theorem d3r (n : Nat) (s : Tape) :
    rep n [true, true, true, false, true, true, true, false] s = rep (2 * n) [true, true, true, false] s :=
  (rep_double n [true, true, true, false] s).symm

theorem rotF3g (n : Nat) (b c : Bool) (s : Tape) : cons false (rep n [b, c, false] s) = rep n [false, b, c] (cons false s) :=
  rep_rot3 n false b c s
theorem rotF4g (n : Nat) (b c d : Bool) (s : Tape) :
    cons false (rep n [b, c, d, false] s) = rep n [false, b, c, d] (cons false s) :=
  rep_rot4 n false b c d s
theorem rotF6g (n : Nat) (b c d e g : Bool) (s : Tape) :
    cons false (rep n [b, c, d, e, g, false] s) = rep n [false, b, c, d, e, g] (cons false s) :=
  rep_rotate n [false] [b, c, d, e, g, false] [false, b, c, d, e, g] rfl s
theorem rotT3 (n : Nat) (s : Tape) : rep n [true, false, true] (cons true s) = cons true (rep n [false, true, true] s) :=
  (rep_rotate n [true] [false, true, true] [true, false, true] rfl s).symm
theorem rotT4 (n : Nat) (s : Tape) :
    rep n [true, false, true, true] (cons true s) = cons true (rep n [false, true, true, true] s) :=
  (rep_rotate n [true] [false, true, true, true] [true, false, true, true] rfl s).symm
theorem rotT4' (n : Nat) (s : Tape) :
    rep n [true, true, false, true] (cons true s) = cons true (rep n [true, false, true, true] s) :=
  (rep_rotate n [true] [true, false, true, true] [true, true, false, true] rfl s).symm
theorem rotF4b (n : Nat) (s : Tape) :
    cons false (cons true (rep n [true, true, false, true] s)) = rep n [false, true, true, true] (cons false (cons true s)) :=
  rep_rotate n [false, true] [true, true, false, true] [false, true, true, true] rfl s
theorem rot31 (n : Nat) (s : Tape) :
    cons false (cons true (rep n [false, true, true, true, false, true] s)) =
      rep n [false, true, false, true, true, true] (cons false (cons true s)) :=
  rep_rotate n [false, true] [false, true, true, true, false, true] [false, true, false, true, true, true] rfl s
theorem rot13b (n : Nat) (s : Tape) :
    rep n [false, true, true, true, false, true] (cons false (cons true (cons true (cons true s)))) =
      cons false (cons true (cons true (cons true (rep n [false, true, false, true, true, true] s)))) :=
  (rep_rotate n [false, true, true, true] [false, true, false, true, true, true] [false, true, true, true, false, true]
    rfl s).symm
theorem abf3 (n : Nat) (a b c : Bool) (s : Tape) : cons a (cons b (cons c (rep n [a, b, c] s))) = rep (n + 1) [a, b, c] s :=
  rfl
theorem abf4 (n : Nat) (a b c d : Bool) (s : Tape) :
    cons a (cons b (cons c (cons d (rep n [a, b, c, d] s)))) = rep (n + 1) [a, b, c, d] s := rfl
theorem abf6 (n : Nat) (s : Tape) :
    cons false (cons true (cons false (cons true (cons true (cons true (rep n [false, true, false, true, true, true] s)))))) =
      rep (n + 1) [false, true, false, true, true, true] s := rfl
theorem abb3 (n : Nat) (a b c : Bool) (s : Tape) : rep n [a, b, c] (cons a (cons b (cons c s))) = rep (n + 1) [a, b, c] s :=
  rep_app_comm n [a, b, c] s
theorem abb4 (n : Nat) (a b c d : Bool) (s : Tape) :
    rep n [a, b, c, d] (cons a (cons b (cons c (cons d s)))) = rep (n + 1) [a, b, c, d] s := rep_app_comm n [a, b, c, d] s
theorem abb6 (n : Nat) (s : Tape) :
    rep n [false, true, false, true, true, true] (cons false (cons true (cons false (cons true (cons true (cons true s)))))) =
      rep (n + 1) [false, true, false, true, true, true] s := rep_app_comm n [false, true, false, true, true, true] s
theorem four_ones (n : Nat) (s : Tape) : rep n [true, true, true, true] s = rep (4 * n) [true] s := (ones_four n s).symm
theorem d4r (n : Nat) (s : Tape) :
    rep n [true, false, true, true, true, false, true, true] s = rep (2 * n) [true, false, true, true] s :=
  (rep_double n [true, false, true, true] s).symm

macro "ev_eq" : tactic => `(tactic| first
  | with_reducible rfl
  | ((try simp only [rep_succ_far, app_cons, app_nil, rep_zero, cons_false_blank]);
     (try simp only [d2, d3, d2r, d3r, d4r, four_ones, rotF3g, rotF4g, rotF6g, rotT3, rotT4, rotT4', rotF4b, rot31, rot13b, app_cons, app_nil, ab1f, ab1b,
       abf3, abf4, abf6, abb3, abb4, abb6, rep_rep, rep_zero, cons_false_blank]);
     tape_cong; done))

end H279

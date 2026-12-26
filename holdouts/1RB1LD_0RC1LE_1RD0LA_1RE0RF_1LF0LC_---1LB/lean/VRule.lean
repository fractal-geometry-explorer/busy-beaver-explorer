import CrossRun

/-!
# From one return to the next, for all sizes

A pair `(z, c)` stands for the cells `0 0^z 1^(c+3)`.  The *narrow shape* is the tape `1^11` (0,2) (0,3)^k (2,m) `END e`
with the head in state F on the leftmost 1, where `END e` is one of three fixed ends.  The run from blank tape comes back
to it again and again (observed, `py/narrow_shape.py`).

`v_rule`: put `V = m + 10 k`.  If `V ≥ 132`, the machine runs from the narrow shape to
`1^(f+4) FRONT (0,3)^k' (2,m') END (e+1)`, head in state F on the leftmost 1 again.  `FRONT`, `f`, `k' - V/12` and
`m' - 5 (V/12)` depend only on `e` and `V mod 12`; they are in the table `rows`.  `v_growth`: so
`4 (m' + 10 k') = 5 V + b` with `b` from the same table.

The proof has three loops, for any number of rounds: `rounds` moves the k words (0,3) into the long block, ten 1s for
each; the long block is cut into words by a rule that `run` applies in one move; `loopB` makes a (0,3) and five 1s out of
two words.  The stretches between them are finite runs with unknown counts, checked by evaluation (`CrossRun.run`).
Kernel only.
-/

namespace H180047.VRule

open TM CrossRun

local notation "O" => false
local notation "I" => true

/-- `n` ones. -/
abbrev ones (n : Nat) : List Bool := List.replicate n true

/-- The cells of a pair. -/
def pair (p : Nat × Nat) : List Bool := List.replicate (p.1 + 1) false ++ ones (p.2 + 3)

def word (ps : List (Nat × Nat)) : List Bool := (ps.map pair).flatten

/-- The three ends. -/
def END : Nat → List (Nat × Nat)
  | 0 => [(0, 3), (0, 12), (0, 3), (2, 2)]
  | 1 => [(0, 2), (0, 2), (2, 2), (2, 2), (0, 3), (2, 2)]
  | _ => [(2, 7), (0, 3), (2, 2)]

/-- `1^(f+4) FRONT (0,3)^k (2,m) END e`, head in state F on the leftmost 1. -/
def arrival (f : Nat) (front : List (Nat × Nat)) (k m e : Nat) : Config :=
  ⟨blank, app (ones (f + 4)) (app (word front) (rep k (pair (0, 3)) (app [O, O, O] (rep (m + 3) [I] (app (word (END e)) blank))))), .F⟩

/-- The narrow shape. -/
abbrev narrow (k m e : Nat) : Config := arrival 7 [(0, 2)] k m e

/-- The words that the head crosses unchanged in state; each is checked on one copy. -/
def rules : List Rule := [
  ⟨.R, .C, [], [O, I, I, I, I, I, O, I, I, I, I, I], [O, I, I, I, I, I, O, I, I, I, I, I], 32⟩,
  ⟨.R, .C, [], [O, I, I, I, I, I, I], [O, I, I, I, I, I, I], 19⟩,
  ⟨.R, .D, [], [I, I, I, I, I, O, I, I, I, I, I, O], [I, O, I, I, I, I, I, O, I, I, I, I], 32⟩,
  ⟨.R, .C, [O], [I, I, I, I, I, I, I, I, I, I, I, I], [I, I, I, I, I, I, I, I, I, I, I, I], 36⟩,
  ⟨.L, .B, [I], [I, I, I, I, I, I, I, I, I, I, I, I], [I, I, I, I, I, O, I, I, I, I, I, O], 64⟩,
  ⟨.L, .A, [I, O], [O, I, I, I, I, I, I], [O, I, I, I, I, I, I], 21⟩,
  ⟨.L, .E, [I, I], [I, I, I, I, I, I, I, I, I, I, I, I], [I, I, I, I, I, O, I, I, I, I, I, O], 64⟩,
  ⟨.L, .C, [I, O, I], [I, I, I, I, I, I, I, I, I, I, I, I], [I, I, I, I, I, O, I, I, I, I, I, O], 64⟩,
  ⟨.L, .A, [I, O, O, I], [I, I, I, I, I, I, I, I, I, I, I, I], [I, I, I, I, I, O, I, I, I, I, I, O], 64⟩,
  ⟨.L, .D, [I, I, O, O, O], [I, I, I, I, I, I, I, I, I, I, I, I], [O, I, I, I, I, I, O, I, I, I, I, I], 64⟩,
  ⟨.L, .D, [I, I, O, O, I], [I, I, I, I, I, I, I, I, I, I, I, I], [I, I, I, I, I, O, I, I, I, I, I, O], 64⟩]

/-- One case: the end, V mod 12, how the long block is split, the lengths of the two finite runs, what stands there when
the second loop starts, and the result `1^(f+4) FRONT (0,3)^(V/12 - 11 + a) (2, 5 (V/12 - 11) + b)`. -/
structure Row where
  e : Nat
  r : Nat
  s : Nat
  n₁ : Nat
  i : Nat
  m : Nat
  n₂ : Nat
  f : Nat
  front : List (Nat × Nat)
  a : Nat
  b : Nat

def rows : List Row := [
  ⟨0, 0, 87, 4098, 5, 38, 1822, 1, [(1, 3), (0, 6), (0, 2)], 11, 55⟩,
  ⟨0, 1, 87, 4023, 5, 38, 1837, 1, [(3, 2), (0, 3), (0, 1)], 11, 55⟩,
  ⟨0, 2, 87, 3978, 5, 38, 1808, 1, [(1, 3)], 13, 55⟩,
  ⟨0, 3, 87, 4021, 5, 38, 1823, 1, [(3, 2)], 13, 55⟩,
  ⟨0, 4, 99, 4704, 6, 43, 2589, 1, [(3, 2), (0, 3), (0, 1)], 11, 65⟩,
  ⟨0, 5, 99, 4395, 6, 43, 2961, 1, [(3, 2), (2, 2)], 10, 70⟩,
  ⟨0, 6, 111, 4940, 7, 48, 3068, 1, [(3, 2), (2, 2)], 10, 75⟩,
  ⟨0, 7, 99, 4457, 6, 43, 2465, 1, [(3, 2), (2, 2)], 11, 65⟩,
  ⟨0, 8, 87, 4044, 5, 38, 2332, 1, [(1, 3), (0, 3), (2, 2)], 11, 60⟩,
  ⟨0, 9, 87, 4087, 5, 38, 2347, 1, [(3, 2), (0, 3), (2, 2)], 11, 60⟩,
  ⟨0, 10, 99, 4770, 6, 43, 3021, 1, [(1, 3)], 13, 70⟩,
  ⟨0, 11, 87, 4093, 5, 38, 2363, 1, [(1, 3), (0, 1), (0, 2)], 12, 60⟩,
  ⟨1, 0, 68, 4473, 7, 25, 4005, 1, [(3, 2), (2, 2)], 14, 57⟩,
  ⟨1, 1, 68, 4428, 7, 25, 3382, 1, [(1, 3), (0, 3), (2, 2)], 14, 52⟩,
  ⟨1, 2, 68, 4471, 7, 25, 3397, 1, [(3, 2), (0, 3), (2, 2)], 14, 52⟩,
  ⟨1, 3, 80, 5234, 8, 30, 4231, 1, [(1, 3)], 16, 62⟩,
  ⟨1, 4, 68, 4477, 7, 25, 3413, 1, [(1, 3), (0, 1), (0, 2)], 15, 52⟩,
  ⟨1, 5, 68, 4614, 7, 25, 3402, 1, [(1, 3), (0, 6), (0, 2)], 15, 52⟩,
  ⟨1, 6, 68, 4539, 7, 25, 3417, 1, [(3, 2), (0, 3), (0, 1)], 15, 52⟩,
  ⟨1, 7, 68, 4494, 7, 25, 3388, 1, [(1, 3)], 17, 52⟩,
  ⟨1, 8, 68, 4537, 7, 25, 3403, 1, [(3, 2)], 17, 52⟩,
  ⟨1, 9, 80, 5300, 8, 30, 4409, 1, [(3, 2), (0, 3), (0, 1)], 15, 62⟩,
  ⟨1, 10, 80, 4991, 8, 30, 4941, 1, [(3, 2), (2, 2)], 14, 67⟩,
  ⟨1, 11, 92, 5616, 9, 35, 5128, 1, [(3, 2), (2, 2)], 14, 72⟩,
  ⟨2, 0, 92, 5962, 11, 5, 3465, 1, [(3, 2), (2, 2)], 16, 27⟩,
  ⟨2, 1, 92, 5917, 11, 5, 2762, 1, [(1, 3), (0, 3), (2, 2)], 16, 22⟩,
  ⟨2, 2, 92, 5960, 11, 5, 2777, 1, [(3, 2), (0, 3), (2, 2)], 16, 22⟩,
  ⟨2, 3, 92, 6275, 11, 5, 4221, 1, [(1, 3)], 18, 32⟩,
  ⟨2, 4, 92, 5966, 11, 5, 2793, 1, [(1, 3), (0, 1), (0, 2)], 17, 22⟩,
  ⟨2, 5, 92, 6103, 11, 5, 2782, 1, [(1, 3), (0, 6), (0, 2)], 17, 22⟩,
  ⟨2, 6, 92, 6028, 11, 5, 2797, 1, [(3, 2), (0, 3), (0, 1)], 17, 22⟩,
  ⟨2, 7, 92, 5983, 11, 5, 2768, 1, [(1, 3)], 19, 22⟩,
  ⟨2, 8, 92, 6026, 11, 5, 2783, 1, [(3, 2)], 19, 22⟩,
  ⟨2, 9, 92, 6341, 11, 5, 4399, 1, [(3, 2), (0, 3), (0, 1)], 17, 32⟩,
  ⟨2, 10, 92, 6032, 11, 5, 5011, 1, [(3, 2), (2, 2)], 16, 37⟩,
  ⟨2, 11, 92, 6169, 11, 5, 5768, 1, [(3, 2), (2, 2)], 16, 42⟩]

abbrev V : List Bool := [O, I, I, I, I, I, I]
abbrev X : List Bool := [I, O, I, I, I, I]
abbrev W : List Bool := [I, O, I, I, I, I, I, O, I, I, I, I]
abbrev H : List Bool := [O, O, O, I, I, I, I, I, I]
/-- `n` copies of a word. -/
def copies (n : Nat) (w : List Bool) : List Bool := (List.replicate n w).flatten

theorem copies_ok (n : Nat) (w : List Bool) (s : Tape) : app (copies n w) s = rep n w s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, List.replicate_succ, List.flatten_cons, ← app_app, rep_succ, ← ih]; rfl

theorem rep_ones (n : Nat) (s : Tape) : rep n [I] s = app (ones n) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih]; rfl

theorem rep_mul (a n : Nat) (s : Tape) : rep (a * n) [I] s = rep n (ones a) s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, Nat.add_comm, rep_add, rep_ones, ih]; rfl

theorem rules_ok : rules.all Rule.ok = true := by decide +kernel

/-- The run from `c` ends, after `n` moves, in a tape with nothing on the left (or only blanks in front of blank tape),
the same right side as `r` and state `q`. -/
def goes (z y : Bool) (n : Nat) (c : SC) (l r : List Tok) (q : St) : Bool :=
  match run rules z y n c with
  | some d => (if z then d.l.all (· == .c false) && l == [] else d.l == l) && norm d.r == norm r && d.q == q
  | none => false

theorem goes_ok {z y n c l r q} (h : goes z y n c l r q = true) (e L R) (hz : z = true → L = blank) (hy : y = true → R = blank) :
    Reach (c.cfg e L R) ⟨tp e L l, tp e R r, q⟩ := by
  unfold goes at h
  split at h
  case h_2 => simp at h
  case h_1 d hd =>
  have g := run_ok rules_ok (e := e) hz hy hd
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, rfl⟩ := h
  have : d.cfg e L R = ⟨tp e L l, tp e R r, d.q⟩ := by
    have h3 : tp e L d.l = tp e L l := by
      cases z
      · simp at h1; rw [h1]
      · simp only [ite_true, Bool.and_eq_true, beq_iff_eq] at h1
        obtain ⟨h1, rfl⟩ := h1
        obtain rfl := hz rfl
        exact zeros_ok e _ h1
    simp only [SC.cfg, h3, norm_eq h2]
  rw [← this]; exact g

/-! ## The rounds -/

theorem rep_one (n : Nat) (w : List Bool) (s : Tape) : rep (n + 1) w s = rep n w (app w s) := (rep_app_comm ..).symm
theorem rep_two (n : Nat) (w : List Bool) (s : Tape) : rep (n + 2) w s = rep n w (app w (app w s)) := by
  rw [rep_app_comm, rep_app_comm]

theorem round_two (k : Nat) (R : Tape) :
    Reach ⟨blank, app (ones 11) (app (pair (0, 2)) (rep (k + 2) V (app [O, O, O, I, I, I] R))), .F⟩
      ⟨blank, app (ones 11) (app (pair (0, 2)) (rep (k + 1) V (app ([O, O, O] ++ ones 13) R))), .F⟩ := by
  have h : goes true false 311 ⟨[], cells (ones 11 ++ pair (0, 2)) ++ .k 0 V :: cells (V ++ V ++ [O, O, O, I, I, I]), .F⟩
      [] (cells (ones 11 ++ pair (0, 2)) ++ .k 0 V :: cells (V ++ [O, O, O] ++ ones 13)) .F = true := by decide +kernel
  rw [rep_two, rep_one]
  exact goes_ok h (fun _ => k) blank R (by simp) (by simp)

theorem round_one (R : Tape) :
    Reach ⟨blank, app (ones 11) (app (pair (0, 2)) (app V (app [O, O, O, I, I, I] R))), .F⟩
      ⟨blank, app (ones 11) (app (pair (0, 2)) (app ([O, O, O] ++ ones 13) R)), .F⟩ := by
  have h : goes true false 227 ⟨[], cells (ones 11 ++ pair (0, 2) ++ V ++ [O, O, O, I, I, I]), .F⟩
      [] (cells (ones 11 ++ pair (0, 2) ++ [O, O, O] ++ ones 13)) .F = true := by decide +kernel
  exact goes_ok h (fun _ => 0) blank R (by simp) (by simp)

/-- **All rounds**: k words (0,3) go into the long block, ten 1s for each. -/
theorem rounds (e : Nat) : ∀ k m, Reach (narrow k m e) (narrow 0 (m + 10 * k) e)
  | 0, m => .refl _
  | k + 1, m => by
    refine .trans ?_ (rounds e k (m + 10) |> fun h => by rwa [show m + 10 + 10 * k = m + 10 * (k + 1) by omega] at h)
    have e3 : ∀ R, rep (m + 3) [I] R = app [I, I, I] (rep m [I] R) := fun R => by rw [Nat.add_comm, rep_add]; rfl
    have e13 : ∀ R, rep (m + 10 + 3) [I] R = app (ones 13) (rep m [I] R) := fun R => by
      rw [show m + 10 + 3 = 13 + m by omega, rep_add]; rfl
    simp only [narrow, arrival, e3, e13]
    cases k with
    | zero => exact round_one _
    | succ k => exact round_two k _

/-! ## The second loop -/

theorem loopB_one (j : Nat) (L R : Tape) :
    Reach ⟨app X (app W L), app H (rep (j + 1) V (app [O, O, O, I, I] R)), .D⟩
      ⟨app X L, app H (rep (j + 2) V (app [O, O, O, I, I] (app (ones 5) R))), .D⟩ := by
  have h : goes false false 210 ⟨cells (X ++ W), cells H ++ .k 0 V :: cells (V ++ [O, O, O, I, I]), .D⟩
      (cells X) (cells H ++ .k 0 V :: cells (V ++ V ++ [O, O, O, I, I] ++ ones 5)) .D = true := by decide +kernel
  rw [rep_two, rep_one]
  exact goes_ok h (fun _ => j) L R (by simp) (by simp)

theorem loopB (L : Tape) : ∀ (n j : Nat) (R : Tape),
    Reach ⟨app X (rep n W L), app H (rep (j + 1) V (app [O, O, O, I, I] R)), .D⟩
      ⟨app X L, app H (rep (n + j + 1) V (app [O, O, O, I, I] (rep n (ones 5) R))), .D⟩
  | 0, j, R => by simpa using Reach.refl _
  | n + 1, j, R => by
    refine .trans (loopB_one j _ R) ?_
    have h := loopB L n (j + 1) (app (ones 5) R)
    rwa [rep_app_comm, show n + (j + 1) + 1 = n + 1 + j + 1 by omega] at h

/-! ## The cases -/

/-- The start of a case behind a front `p` (the narrow shape has `p = [(0, 2)]`, `h = 132`): the long block of
`12 n + h + r + 3` ones, cut in three. -/
def Row.start (p : List (Nat × Nat)) (h : Nat) (x : Row) : SC :=
  ⟨[], cells (ones 11 ++ word p ++ [O, O, O] ++ ones (h + 3 + x.r - x.s)) ++ .k 0 (ones 12) :: cells (ones x.s ++ word (END x.e)), .F⟩

/-- The two finite runs of a case. -/
def Row.check (p : List (Nat × Nat)) (h : Nat) (x : Row) : Bool :=
  decide (x.s ≤ h + 3 ∧ 1 ≤ x.i ∧ 2 ≤ x.m) &&
  match run rules true true x.n₁ (x.start p h) with
  | none => false
  | some c =>
    c.q == .D &&
    match strip X c.l, strip (H ++ copies x.i V ++ [O, O, O] ++ ones x.m) c.r with
    | some (.k 0 w :: l), some r =>
      w == W &&
      goes true true x.n₂ ⟨cells X ++ l, cells H ++ .k 0 V :: cells (copies x.i V ++ [O, O, O] ++ ones x.m) ++ .k 0 (ones 5) :: r, .D⟩
        [] (cells (ones (x.f + 4) ++ word x.front ++ copies x.a V) ++ .k 0 V :: cells ([O, O, O] ++ ones (x.b + 3)) ++
          .k 0 (ones 5) :: cells (word (END ((x.e + 1) % 3)))) .F
    | _, _ => false

theorem Row.ok {p : List (Nat × Nat)} {b : Nat} {x : Row} (h : x.check p b = true) (n : Nat) :
    Reach (arrival 7 p 0 (12 * n + b + x.r) x.e) (arrival x.f x.front (n + x.a) (5 * n + x.b) ((x.e + 1) % 3)) := by
  unfold Row.check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hs, hi, hm⟩, h⟩ := h
  split at h
  case h_1 => simp at h
  case h_2 c hc =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hq, h⟩ := h
  split at h
  case h_2 => simp at h
  case h_1 w l r hl hr =>
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  obtain ⟨i, hi⟩ : ∃ i, x.i = i + 1 := ⟨x.i - 1, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, x.m = 2 + m := ⟨x.m - 2, by omega⟩
  have g1 := run_ok rules_ok (e := fun _ => n) (L := blank) (R := blank) (by simp) (by simp) hc
  have g2 := loopB (tp (fun _ => n) blank l) n i (app (ones m) (tp (fun _ => n) blank r))
  have g3 := goes_ok h (fun _ => n) blank blank (by simp) (by simp)
  have e1 : arrival 7 p 0 (12 * n + b + x.r) x.e = (x.start p b).cfg (fun _ => n) blank blank := by
    simp only [arrival, SC.cfg, Row.start, tp_append, tp_cells, tp, rep_zero, ← app_app, ← rep_ones, ← rep_mul, ← rep_add]
    rw [show b + 3 + x.r - x.s + (12 * n + x.s) = 12 * n + b + x.r + 3 by omega]
  have e2 : c.cfg (fun _ => n) blank blank = ⟨app X (rep n W (tp (fun _ => n) blank l)),
      app H (rep (i + 1) V (app [O, O, O, I, I] (app (ones m) (tp (fun _ => n) blank r)))), .D⟩ := by
    simp only [SC.cfg, strip_ok hl, strip_ok hr, hq, hi, hm, ← app_app, copies_ok, tp, ← rep_ones, rep_add 2 m]
    rfl
  have e3 : app [O, O, O, I, I] (rep n (ones 5) (app (ones m) (tp (fun _ => n) blank r)))
      = app [O, O, O] (app (ones x.m) (rep n (ones 5) (tp (fun _ => n) blank r))) := by
    rw [← rep_mul, ← rep_mul, ← rep_ones, ← rep_ones, ← rep_add, hm, Nat.add_comm (5 * n) m, ← rep_add,
      Nat.add_assoc, rep_add 2]
    rfl
  have e4 : (⟨app X (tp (fun _ => n) blank l),
      app H (rep (n + i + 1) V (app [O, O, O, I, I] (rep n (ones 5) (app (ones m) (tp (fun _ => n) blank r))))), .D⟩ : Config)
      = SC.cfg ⟨cells X ++ l, cells H ++ .k 0 V :: cells (copies x.i V ++ [O, O, O] ++ ones x.m) ++ .k 0 (ones 5) :: r, .D⟩
        (fun _ => n) blank blank := by
    simp only [SC.cfg, tp_append, tp_cells, tp, ← app_app, copies_ok]
    rw [e3, Nat.add_assoc, rep_add, hi]
  have e5 : (⟨tp (fun _ => n) blank [], tp (fun _ => n) blank (cells (ones (x.f + 4) ++ word x.front ++ copies x.a V) ++
        .k 0 V :: cells ([O, O, O] ++ ones (x.b + 3)) ++ .k 0 (ones 5) :: cells (word (END ((x.e + 1) % 3)))), .F⟩ : Config)
      = arrival x.f x.front (n + x.a) (5 * n + x.b) ((x.e + 1) % 3) := by
    simp only [arrival, tp_append, tp_cells, tp, ← app_app, copies_ok]
    rw [Nat.add_comm n x.a, rep_add x.a n, ← rep_ones (x.b + 3), ← rep_mul, ← rep_add (x.b + 3) (5 * n),
      show x.b + 3 + 5 * n = 5 * n + x.b + 3 by omega]
    rfl
  rw [e1, ← e5]
  refine .trans g1 (.trans ?_ g3)
  rw [e2, ← e4]
  exact g2

/-- A long list checked in pieces of `c`, which keeps the memory low. -/
theorem all_pieces {α : Type} {l : List α} {p : α → Bool} (c N : Nat) (h : ∀ i < N, ((l.drop (c * i)).take c).all p = true)
    (hl : l.length ≤ c * N) : ∀ x ∈ l, p x = true := by
  intro x hx
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hx
  have hc : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hi : n / c < N := (Nat.div_lt_iff_lt_mul hc).2 (by rw [Nat.mul_comm]; omega)
  refine List.all_eq_true.1 (h _ hi) _ (List.mem_of_getElem? (i := n % c) ?_)
  rw [List.getElem?_take_of_lt (Nat.mod_lt _ hc), List.getElem?_drop, Nat.div_add_mod, List.getElem?_eq_getElem hn]

theorem check_0 : ((rows.drop 0).take 6).all (Row.check [(0, 2)] 132) = true := by decide +kernel
theorem check_1 : ((rows.drop 6).take 6).all (Row.check [(0, 2)] 132) = true := by decide +kernel
theorem check_2 : ((rows.drop 12).take 6).all (Row.check [(0, 2)] 132) = true := by decide +kernel
theorem check_3 : ((rows.drop 18).take 6).all (Row.check [(0, 2)] 132) = true := by decide +kernel
theorem check_4 : ((rows.drop 24).take 6).all (Row.check [(0, 2)] 132) = true := by decide +kernel
theorem check_5 : ((rows.drop 30).take 6).all (Row.check [(0, 2)] 132) = true := by decide +kernel

theorem rows_check : ∀ x ∈ rows, x.check [(0, 2)] 132 = true :=
  all_pieces 6 6 (fun
    | 0, _ => check_0 | 1, _ => check_1 | 2, _ => check_2 | 3, _ => check_3 | 4, _ => check_4 | 5, _ => check_5
    | i + 6, h => by omega) (by decide)

/-- Every end and every remainder has its row. -/
theorem rows_all : ∀ e < 3, ∀ r < 12, ∃ x ∈ rows, x.e = e ∧ x.r = r := by decide +kernel

/-- **From one return to the next.**  From the narrow shape with any numbers `k`, `m` with `V = m + 10 k ≥ 132`, the machine
reaches, after at least one step, the shape that the row for the end and `V mod 12` says, with the next end. -/
theorem v_rule {e k m : Nat} (he : e < 3) (hV : 132 ≤ m + 10 * k) :
    ∃ x ∈ rows, x.e = e ∧ x.r = (m + 10 * k) % 12 ∧ ∃ t, 0 < t ∧ steps t (narrow k m e) =
      some (arrival x.f x.front ((m + 10 * k) / 12 - 11 + x.a) (5 * ((m + 10 * k) / 12 - 11) + x.b) ((e + 1) % 3)) := by
  obtain ⟨x, hx, rfl, hr⟩ := rows_all e he ((m + 10 * k) % 12) (Nat.mod_lt _ (by omega))
  refine ⟨x, hx, rfl, hr, ?_⟩
  have h := Row.ok (rows_check x hx) ((m + 10 * k) / 12 - 11)
  rw [show 12 * ((m + 10 * k) / 12 - 11) + 132 + x.r = m + 10 * k by omega] at h
  obtain ⟨t, ht⟩ := (rounds x.e k m).trans h
  refine ⟨t, Nat.pos_of_ne_zero ?_, ht⟩
  rintro rfl
  -- in no steps the first block would have to be the same
  have hf : ∀ x ∈ rows, x.f = 1 ∧ x.front ≠ [] := by decide +kernel
  obtain ⟨hf, hp⟩ := hf x hx
  obtain ⟨p, ps, hp⟩ := List.exists_cons_of_ne_nil hp
  simp only [steps_zero, Option.some.injEq, arrival, Cfg.mk.injEq] at ht
  have := congrFun ht.2.1 5
  rw [hf, hp] at this
  simp [word, pair, ones, List.replicate, cons] at this

/-- **V grows by 5/4 each time**, up to a small change that depends on the row: with `V = m + 10 k` before and
`V' = m' + 10 k'` after, `5 V - 25 ≤ 4 V' ≤ 5 V + 213`, and `V' > V`. -/
theorem v_growth {x : Row} (hx : x ∈ rows) {V : Nat} (hr : x.r = V % 12) (hV : 132 ≤ V) :
    let V' := (5 * (V / 12 - 11) + x.b) + 10 * (V / 12 - 11 + x.a)
    4 * V' + 660 + 5 * x.r = 5 * V + 40 * x.a + 4 * x.b ∧ 5 * V ≤ 4 * V' + 25 ∧ 4 * V' ≤ 5 * V + 213 ∧ V < V' := by
  have h : ∀ x ∈ rows, 660 + 5 * x.r ≤ 40 * x.a + 4 * x.b + 25 ∧ 40 * x.a + 4 * x.b ≤ 660 + 5 * x.r + 213 := by decide +kernel
  have := h x hx
  dsimp only
  omega

#print axioms v_rule
#print axioms v_growth

end H180047.VRule

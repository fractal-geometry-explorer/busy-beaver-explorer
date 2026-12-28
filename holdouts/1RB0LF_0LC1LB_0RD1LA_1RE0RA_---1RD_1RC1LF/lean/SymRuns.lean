import TM

/-!
# Runs whose lengths depend on two parameters

`TM/RLE.lean` runs a machine on a tape of runs w^n with numbers n.  Here a run length is `a + b·i + c·j` for unknown i and j, so one
evaluation follows the machine for all values of i and j at once.  Moves are single steps and crossings of a whole run (`emove`), as
there; the right end of the tape may be left open (`toEdge` stops when the head walks off what is known).

* `emove_spec`, `toEdge_spec`: every move is made of the machine's own steps, and the step count (again `a + b·i + c·j`) is exact.
* `canon`, `dn_canon`: the runs of one side in a normal form, so that the tapes of two laps can be compared; the tape is unchanged.

Any machine `δ` with decidable states.  Which word is a run and where a period starts is found by unverified search; a bad guess can only
make a move fail.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace TM.Sym
open TM

/-- A count `a + b·i + c·j`. -/
structure Aff where
  a : Nat
  b : Nat := 0
  c : Nat := 0
  deriving DecidableEq, Repr

namespace Aff
def one : Aff := ⟨1, 0, 0⟩
def add (x y : Aff) : Aff := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
def smul (m : Nat) (x : Aff) : Aff := ⟨m * x.a, m * x.b, m * x.c⟩
def isLit (x : Aff) : Bool := x.a == 1 && x.b == 0 && x.c == 0
def isZero (x : Aff) : Bool := x.a == 0 && x.b == 0 && x.c == 0
end Aff

abbrev Items := List (List Bool × Aff)

def litOf (w : List Bool) (s : Items) : Items := if w.isEmpty then s else (w, .one) :: s

/-! canonical form -/

/-- take copies of `w` off the front of `l` -/
def peelW (w : List Bool) : Nat → List Bool → Nat × List Bool
  | 0, l => (0, l)
  | f + 1, l => if w.isPrefixOf l then let r := peelW w f (l.drop w.length); (r.1 + 1, r.2) else (0, l)

/-- `l` agrees with its shift by `p` for `m` cells -/
def agree : Nat → List Bool → List Bool → Bool
  | 0, _, _ => true
  | m + 1, x :: l, y :: l' => x == y && agree m l l'
  | _ + 1, _, _ => false

def minRun : Nat := 40

def findPeriod (l : List Bool) : Option Nat :=
  [1, 2, 3, 4, 5, 6, 8, 10, 12].find? fun p => agree ((minRun - 1) * p) l (l.drop p)

/-- absorb copies at the front of what follows a run -/
def absorb (w : List Bool) (k : Aff) : Items → Items
  | (x, j) :: r =>
    if j.isLit then
      let (m, x') := peelW w x.length x
      let k := k.add ⟨m, 0, 0⟩
      if x'.isEmpty then
        match r with
        | (y, j') :: r' => if y == w && !j'.isLit then (w, k.add j') :: r' else (w, k) :: r
        | [] => [(w, k)]
      else (w, k) :: (x', j) :: r
    else if x == w then (w, k.add j) :: r else (w, k) :: (x, j) :: r
  | [] => [(w, k)]

def pushCell (c : Bool) : Items → Items
  | [] => if c then [([c], .one)] else []
  | (w, k) :: r =>
    if k.isLit then
      let w' := c :: w
      match findPeriod w' with
      | some p => let u := w'.take p; let (m, x) := peelW u w'.length w'
                  absorb u ⟨m, 0, 0⟩ (litOf x r)
      | none => (w', .one) :: r
    else if w.getLast? == some c then
      absorb (c :: w.dropLast) k (pushCell c r)
    else ([c], .one) :: (w, k) :: r

def pushWord (w : List Bool) (s : Items) : Items := w.foldr pushCell s

def rootLen (w : List Bool) : Nat :=
  ([1, 2, 3, 4, 5, 6, 8, 12].find? fun p => w.length % p == 0 && agree (w.length - p) w (w.drop p)).getD w.length

def pushRun (w : List Bool) (k : Aff) (s : Items) : Items :=
  if k.b == 0 && k.c == 0 && k.a < minRun then (List.replicate k.a w).foldr pushWord s
  else
    let p := rootLen w
    let u := w.take p
    let (m, x) := peelW u w.length w
    if x.isEmpty && 0 < m then absorb u (k.smul m) s else absorb w k s

def canon (s : Items) : Items := s.foldr (fun x s => pushRun x.1 x.2 s) []

/-! the engine -/
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) [DecidableEq Q]

structure ECfg (Q : Type) where
  l : Items
  ll : List Bool
  rr : List Bool
  r : Items
  q : Q
  n : Aff

def Aff.pred (x : Aff) : Aff := ⟨x.a - 1, x.b, x.c⟩
def consRun (w : List Bool) (k : Aff) (s : Items) : Items := if k.isZero then s else (w, k) :: s

def tryR (q : Q) (u w : List Bool) : Option (List Bool × Nat) :=
  match findR δ 400 0 (u, w, q) with
  | none => none
  | some n => match bsteps δ n (u, w, q) with
    | some (v, [], q') => if q' = q ∧ v.take u.length = u then some (v.drop u.length, n) else none
    | _ => none

def tryL (q : Q) (u w : List Bool) : Option (List Bool × Nat) :=
  match findL δ q u 400 0 (w, u, q) with
  | none => none
  | some n => match bsteps δ n (w, u, q) with
    | some ([], r, q') => if q' = q ∧ r.take u.length = u then some (r.drop u.length, n) else none
    | _ => none

def halfA (k : Aff) : Option Aff :=
  if k.a % 2 = 0 ∧ k.b % 2 = 0 ∧ k.c % 2 = 0 then some ⟨k.a / 2, k.b / 2, k.c / 2⟩ else none

/-- cross a run to the right, by its word or by two copies of it -/
def crossR1 (q : Q) (u w : List Bool) (k : Aff) : Option (List Bool × Aff × Aff) :=
  match tryR δ q u w with
  | some (v, n) => some (v, k, k.smul n)
  | none => match halfA k with
    | none => none
    | some h => match tryR δ q u (w ++ w) with
      | some (v, n) => some (v, h, h.smul n)
      | none => none

def crossR (q : Q) (ll w : List Bool) (k : Aff) : Option (Nat × List Bool × Aff × Aff) :=
  [0, 1, 2, 3, 4, 5].findSome? fun j =>
    if ll.length < j then none else (crossR1 δ q (ll.take j) w k).map fun x => (j, x)

def crossL1 (q : Q) (u w : List Bool) (k : Aff) : Option (List Bool × Aff × Aff) :=
  match tryL δ q u w with
  | some (v, n) => some (v, k, k.smul n)
  | none => match halfA k with
    | none => none
    | some h => match tryL δ q u (w ++ w) with
      | some (v, n) => some (v, h, h.smul n)
      | none => none

def crossL (q : Q) (rr w : List Bool) (k : Aff) : Option (Nat × List Bool × Aff × Aff) :=
  [1, 2, 3].findSome? fun j => if rr.length < j then none else (crossL1 δ q (rr.take j) w k).map fun x => (j, x)

def emove (op : Bool) (c : ECfg Q) : Option (ECfg Q) :=
  match c.rr with
  | [] =>
    match c.r with
    | [] => if op then none else some { c with rr := [false] }
    | (w, k) :: r =>
      if k.isLit then some { c with rr := w, r := r } else
      match crossR δ c.q c.ll w k with
      | some (j, v, k', n) =>
        some { c with l := (v, k') :: litOf (c.ll.drop j) c.l, ll := c.ll.take j, r := r, n := c.n.add n }
      | none => if k.a = 0 then none else some { c with rr := w, r := consRun w k.pred r }
  | x :: rr =>
    match δ c.q x with
    | none => none
    | some (y, .R, q) => some { c with ll := y :: c.ll, rr := rr, q := q, n := c.n.add .one }
    | some (y, .L, q) =>
      match c.ll with
      | b :: ll => some { c with ll := ll, rr := b :: y :: rr, q := q, n := c.n.add .one }
      | [] =>
        match c.l with
        | [] => some { c with ll := [false] }
        | (w, k) :: l =>
          if k.isLit then some { c with ll := w, l := l } else
          match crossL δ c.q c.rr w k with
          | some (j, v, k', n) =>
            some { c with l := l, rr := c.rr.take j, r := (v, k') :: litOf (c.rr.drop j) c.r, n := c.n.add n }
          | none => if k.a = 0 then none else some { c with ll := w, l := consRun w k.pred l }

/-- moves until the right side is used up (open tape) -/
def toEdge : Nat → ECfg Q → Option (ECfg Q)
  | 0, _ => none
  | f + 1, c => if c.rr.isEmpty && c.r.isEmpty then some c else
    match emove δ true c with
    | none => none
    | some c => toEdge f c

/-! ## What it stands for -/

variable (i j : Nat)

def Aff.ev (x : Aff) : Nat := x.a + x.b * i + x.c * j

@[simp] theorem Aff.ev_one : Aff.one.ev i j = 1 := by simp [Aff.ev, Aff.one]
@[simp] theorem Aff.ev_add (x y : Aff) : (x.add y).ev i j = x.ev i j + y.ev i j := by
  simp only [Aff.ev, Aff.add, Nat.add_mul]; omega
@[simp] theorem Aff.ev_smul (m : Nat) (x : Aff) : (x.smul m).ev i j = m * x.ev i j := by
  simp only [Aff.ev, Aff.smul, Nat.mul_add, Nat.mul_assoc]
theorem Aff.isLit_ev {x : Aff} (h : x.isLit = true) : x.ev i j = 1 := by
  simp only [Aff.isLit, Bool.and_eq_true, beq_iff_eq] at h
  simp [Aff.ev, h.1.1, h.1.2, h.2]
theorem Aff.isZero_ev {x : Aff} (h : x.isZero = true) : x.ev i j = 0 := by
  simp only [Aff.isZero, Bool.and_eq_true, beq_iff_eq] at h
  simp [Aff.ev, h.1.1, h.1.2, h.2]
@[simp] theorem Aff.ev_lit (m : Nat) : (⟨m, 0, 0⟩ : Aff).ev i j = m := by simp [Aff.ev]

/-- the tape of items, in front of `B` -/
def dn : Items → Tape → Tape
  | [], B => B
  | (w, k) :: s, B => rep (k.ev i j) w (dn s B)

@[simp] theorem dn_nil (B : Tape) : dn i j [] B = B := rfl
@[simp] theorem dn_cons (w : List Bool) (k : Aff) (s : Items) (B : Tape) :
    dn i j ((w, k) :: s) B = rep (k.ev i j) w (dn i j s B) := rfl

theorem dn_litOf (w : List Bool) (s : Items) (B : Tape) : dn i j (litOf w s) B = app w (dn i j s B) := by
  unfold litOf
  split
  · rename_i h; rw [List.isEmpty_iff] at h; subst h; rfl
  · simp [rep_one]

theorem peelW_spec (w : List Bool) : ∀ (f : Nat) (l : List Bool) (B : Tape),
    app l B = rep (peelW w f l).1 w (app (peelW w f l).2 B)
  | 0, l, B => rfl
  | f + 1, l, B => by
    unfold peelW
    split
    · rename_i h
      obtain ⟨t, rfl⟩ := List.isPrefixOf_iff_prefix.mp h
      simp only [List.drop_left, rep_succ]
      rw [← peelW_spec w f t B, app_app]
    · rfl

theorem rep_mul (u w : List Bool) (m : Nat) (h : ∀ B, app w B = rep m u B) (k : Nat) (B : Tape) :
    rep k w B = rep (m * k) u B := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, h, ih, ← rep_add, Nat.mul_succ, Nat.add_comm]

theorem dn_absorb (w : List Bool) (k : Aff) (s : Items) (B : Tape) :
    dn i j (absorb w k s) B = rep (k.ev i j) w (dn i j s B) := by
  match s with
  | [] => rfl
  | (x, l) :: r =>
    unfold absorb
    dsimp only
    split
    · rename_i hl
      have e := peelW_spec w x.length x (dn i j r B)
      simp only [dn_cons, Aff.isLit_ev i j hl, rep_one]
      split
      · rename_i hx
        rw [List.isEmpty_iff] at hx
        rw [hx] at e
        rw [e]
        split
        · rename_i y j' r'
          split
          · rename_i hy
            simp only [Bool.and_eq_true, beq_iff_eq] at hy
            obtain ⟨rfl, -⟩ := hy
            simp [rep_add]
          · simp [rep_add]
        · simp [rep_add]
      · rw [e]; simp [rep_add, rep_one, Aff.isLit_ev i j hl]
    · split
      · rename_i hx
        simp only [beq_iff_eq] at hx
        subst hx
        simp [rep_add]
      · rfl

theorem dn_pushCell (c : Bool) : ∀ s : Items, dn i j (pushCell c s) blank = cons c (dn i j s blank)
  | [] => by
    unfold pushCell
    cases c
    · simp [cons_false_blank]
    · simp [rep_one]
  | (w, k) :: r => by
    unfold pushCell
    split
    · rename_i hl
      dsimp only
      simp only [dn_cons, Aff.isLit_ev i j hl, rep_one]
      rw [← app_cons]
      split
      · rename_i p _
        rw [dn_absorb, dn_litOf]
        have e := peelW_spec ((c :: w).take p) (c :: w).length (c :: w) (dn i j r blank)
        rw [e]; simp
      · simp [rep_one]
    · split
      · rename_i h
        simp only [beq_iff_eq] at h
        rw [dn_absorb, dn_pushCell c r]
        have h2 : [c] ++ w = (c :: w.dropLast) ++ [c] := by
          obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
          simp
        exact (rep_rotate _ [c] w _ h2 _).symm
      · simp [rep_one]

theorem dn_pushWord (w : List Bool) (s : Items) : dn i j (pushWord w s) blank = app w (dn i j s blank) := by
  unfold pushWord
  induction w with
  | nil => rfl
  | cons a w ih => rw [List.foldr_cons, dn_pushCell, ih]; rfl

theorem dn_pushRun (w : List Bool) (k : Aff) (s : Items) :
    dn i j (pushRun w k s) blank = rep (k.ev i j) w (dn i j s blank) := by
  unfold pushRun
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    have e : k.ev i j = k.a := by simp [Aff.ev, h.1.1, h.1.2]
    rw [e]
    generalize k.a = n
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldr_cons, dn_pushWord, ih]; rfl
  · dsimp only
    split
    · rename_i h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at h
      rw [dn_absorb, Aff.ev_smul]
      refine (rep_mul _ _ _ (fun B => ?_) _ _).symm
      have e := peelW_spec (w.take (rootLen w)) w.length w B
      rw [h.1] at e
      exact e
    · exact dn_absorb i j w k s blank

theorem dn_canon (s : Items) : dn i j (canon s) blank = dn i j s blank := by
  unfold canon
  induction s with
  | nil => rfl
  | cons x s ih => rw [List.foldr_cons, dn_pushRun, ih]; rfl

theorem dn_consRun (w : List Bool) (k : Aff) (s : Items) (B : Tape) :
    dn i j (consRun w k s) B = rep (k.ev i j) w (dn i j s B) := by
  unfold consRun
  split
  · rename_i h; rw [Aff.isZero_ev i j h]; rfl
  · rfl

theorem rep_pred (k : Aff) (h : k.a ≠ 0) (w : List Bool) (B : Tape) :
    rep (k.ev i j) w B = app w (rep (k.pred.ev i j) w B) := by
  have : k.ev i j = k.pred.ev i j + 1 := by simp only [Aff.ev, Aff.pred]; omega
  rw [this, rep_succ]

/-! the engine -/
section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) [DecidableEq Q]

theorem tryR_spec {q : Q} {u w v : List Bool} {n : Nat} (h : tryR δ q u w = some (v, n)) (k : Nat) (L R : Tape) :
    steps δ (n * k) ⟨app u L, rep k w R, q⟩ = some ⟨app u (rep k v L), R, q⟩ := by
  rw [Nat.mul_comm]
  refine cross_r δ (fun L R => ?_) k L R
  unfold tryR at h
  split at h
  · cases h
  · rename_i m _
    split at h
    · rename_i x q' hb
      split at h
      · rename_i hc
        obtain ⟨rfl, hu⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := bsteps_spec δ _ hb L R
        rw [this, app_app, app_nil]
        congr 2
        conv => lhs; rw [← List.take_append_drop u.length x, hu]
      · cases h
    · cases h

theorem tryL_spec {q : Q} {u w v : List Bool} {n : Nat} (h : tryL δ q u w = some (v, n)) (k : Nat) (L R : Tape) :
    steps δ (n * k) ⟨rep k w L, app u R, q⟩ = some ⟨L, app u (rep k v R), q⟩ := by
  rw [Nat.mul_comm]
  refine cross_l δ (fun L R => ?_) k L R
  unfold tryL at h
  split at h
  · cases h
  · rename_i m _
    split at h
    · rename_i x q' hb
      split at h
      · rename_i hc
        obtain ⟨rfl, hu⟩ := hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have := bsteps_spec δ _ hb L R
        rw [this, app_app, app_nil]
        congr 2
        conv => lhs; rw [← List.take_append_drop u.length x, hu]
      · cases h
    · cases h

theorem halfA_spec {k h : Aff} (e : halfA k = some h) : k.ev i j = 2 * h.ev i j := by
  unfold halfA at e
  split at e
  · rename_i hk
    simp only [Option.some.injEq] at e
    subst e
    have e1 : k.a = 2 * (k.a / 2) := by omega
    have e2 : k.b = 2 * (k.b / 2) := by omega
    have e3 : k.c = 2 * (k.c / 2) := by omega
    simp only [Aff.ev, Nat.mul_add, ← Nat.mul_assoc]
    rw [← e1, ← e2, ← e3]
  · cases e

theorem rep_two (n : Nat) (w : List Bool) (B : Tape) : rep n (w ++ w) B = rep (2 * n) w B :=
  rep_mul w (w ++ w) 2 (fun B => by rw [← app_app]; rfl) n B

theorem crossR1_spec {q : Q} {u w v : List Bool} {k k' n : Aff} (h : crossR1 δ q u w k = some (v, k', n)) (L R : Tape) :
    steps δ (n.ev i j) ⟨app u L, rep (k.ev i j) w R, q⟩ = some ⟨app u (rep (k'.ev i j) v L), R, q⟩ := by
  unfold crossR1 at h
  split at h
  · rename_i ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [Aff.ev_smul]
    exact tryR_spec δ ht _ L R
  · split at h
    · cases h
    · rename_i hh
      split at h
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [Aff.ev_smul, halfA_spec i j hh, ← rep_two]
        exact tryR_spec δ ht _ L R
      · cases h

theorem crossL1_spec {q : Q} {u w v : List Bool} {k k' n : Aff} (h : crossL1 δ q u w k = some (v, k', n)) (L R : Tape) :
    steps δ (n.ev i j) ⟨rep (k.ev i j) w L, app u R, q⟩ = some ⟨L, app u (rep (k'.ev i j) v R), q⟩ := by
  unfold crossL1 at h
  split at h
  · rename_i ht
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rw [Aff.ev_smul]
    exact tryL_spec δ ht _ L R
  · split at h
    · cases h
    · rename_i hh
      split at h
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [Aff.ev_smul, halfA_spec i j hh, ← rep_two]
        exact tryL_spec δ ht _ L R
      · cases h

theorem crossR_spec' {q : Q} {ll w v : List Bool} {p : Nat} {k k' n : Aff} (h : crossR δ q ll w k = some (p, v, k', n)) (L R : Tape) :
    steps δ (n.ev i j) ⟨app ll L, rep (k.ev i j) w R, q⟩ =
      some ⟨app (ll.take p) (rep (k'.ev i j) v (app (ll.drop p) L)), R, q⟩ := by
  unfold crossR at h
  obtain ⟨p', -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    have := crossR1_spec i j δ hx (app (ll.drop p') L) R
    rw [app_app, List.take_append_drop] at this
    exact this

theorem crossL_spec' {q : Q} {rr w v : List Bool} {p : Nat} {k k' n : Aff} (h : crossL δ q rr w k = some (p, v, k', n)) (L R : Tape) :
    steps δ (n.ev i j) ⟨rep (k.ev i j) w L, app rr R, q⟩ =
      some ⟨L, app (rr.take p) (rep (k'.ev i j) v (app (rr.drop p) R)), q⟩ := by
  unfold crossL at h
  obtain ⟨p', -, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h
  · simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨x, hx, rfl, rfl⟩ := h
    have := crossL1_spec i j δ hx L (app (rr.drop p') R)
    rw [app_app, List.take_append_drop] at this
    exact this

/-- the machine's configuration, with the tape `R` to the right of what the items describe -/
def ECfg.cfg (c : ECfg Q) (R : Tape) : Cfg Q := ⟨app c.ll (dn i j c.l blank), app c.rr (dn i j c.r R), c.q⟩

/-- `c'` is reached from `c` in the difference of their step counts -/
def Goes (R : Tape) (c c' : ECfg Q) : Prop :=
  ∃ m, c'.n.ev i j = c.n.ev i j + m ∧ steps δ m (c.cfg i j R) = some (c'.cfg i j R)

variable {i j} {δ}

theorem Goes.refl {R : Tape} (c : ECfg Q) : Goes i j δ R c c := ⟨0, rfl, rfl⟩

theorem Goes.trans {R : Tape} {a b c : ECfg Q} (h : Goes i j δ R a b) (h' : Goes i j δ R b c) : Goes i j δ R a c := by
  obtain ⟨m, h1, h2⟩ := h
  obtain ⟨n, h3, h4⟩ := h'
  exact ⟨m + n, by omega, steps_seq δ h2 h4⟩

theorem Goes.same {R : Tape} {a b : ECfg Q} (hn : b.n = a.n) (h : a.cfg i j R = b.cfg i j R) : Goes i j δ R a b :=
  ⟨0, by rw [hn]; rfl, by rw [h]; rfl⟩

theorem emove_spec {op : Bool} {c c' : ECfg Q} (h : emove δ op c = some c') {R : Tape} (hR : op = false → R = blank) :
    Goes i j δ R c c' := by
  obtain ⟨l, ll, rr, r, q, n⟩ := c
  unfold emove at h
  split at h
  · rename_i hrr
    (try dsimp only at hrr h); subst hrr
    split at h
    · split at h
      · cases h
      · rename_i ho
        simp only [Option.some.injEq] at h; subst h
        refine Goes.same rfl ?_
        have := hR (by simpa using ho); subst this
        simp [ECfg.cfg, cons_false_blank]
    · rename_i w k r'
      split at h
      · rename_i hl
        simp only [Option.some.injEq] at h; subst h
        refine Goes.same rfl ?_
        simp [ECfg.cfg, Aff.isLit_ev i j hl, rep_one]
      · split at h
        · rename_i p v k' m hc
          simp only [Option.some.injEq] at h; subst h
          refine ⟨m.ev i j, by simp, ?_⟩
          have := crossR_spec' i j δ hc (dn i j l blank) (dn i j r' R)
          simpa [ECfg.cfg, dn_litOf] using this
        · split at h
          · cases h
          · rename_i hk
            simp only [Option.some.injEq] at h; subst h
            refine Goes.same rfl ?_
            simp only [ECfg.cfg, dn_cons, app_nil, dn_consRun]
            rw [rep_pred i j k hk]
  · rename_i x rr' hrr
    (try dsimp only at hrr h); subst hrr
    split at h
    · cases h
    · rename_i y q' hd
      simp only [Option.some.injEq] at h; subst h
      refine ⟨1, by simp, ?_⟩
      simp only [ECfg.cfg, app_cons]
      rw [steps_succ_of_step δ 0 (c' := ⟨cons y (app ll (dn i j l blank)), app rr' (dn i j r R), q'⟩) (by simp [step, hd])]
      rfl
    · rename_i y q' hd
      split at h
      · rename_i b ll'
        simp only [Option.some.injEq] at h; subst h
        refine ⟨1, by simp, ?_⟩
        simp only [ECfg.cfg, app_cons]
        rw [steps_succ_of_step δ 0 (c' := ⟨app ll' (dn i j l blank), cons b (cons y (app rr' (dn i j r R))), q'⟩)
          (by simp [step, hd])]
        rfl
      · split at h
        · simp only [Option.some.injEq] at h; subst h
          refine Goes.same rfl ?_
          simp [ECfg.cfg, cons_false_blank]
        · rename_i w k l'
          split at h
          · rename_i hk
            simp only [Option.some.injEq] at h; subst h
            refine Goes.same rfl ?_
            simp [ECfg.cfg, Aff.isLit_ev i j hk, rep_one]
          · split at h
            · rename_i p v k' m hc
              simp only [Option.some.injEq] at h; subst h
              refine ⟨m.ev i j, by simp, ?_⟩
              have := crossL_spec' i j δ hc (dn i j l' blank) (dn i j r R)
              simpa [ECfg.cfg, dn_litOf] using this
            · split at h
              · cases h
              · rename_i hk
                simp only [Option.some.injEq] at h; subst h
                refine Goes.same rfl ?_
                simp only [ECfg.cfg, dn_cons, app_nil, dn_consRun]
                rw [rep_pred i j k hk]

theorem toEdge_spec {R : Tape} : ∀ (f : Nat) {c c' : ECfg Q}, toEdge δ f c = some c' →
    Goes i j δ R c c' ∧ c'.rr = [] ∧ c'.r = []
  | 0, _, _, h => by cases h
  | f + 1, c, c', h => by
    unfold toEdge at h
    split at h
    · rename_i he
      simp only [Option.some.injEq] at h; subst h
      simp only [Bool.and_eq_true, List.isEmpty_iff] at he
      exact ⟨Goes.refl _, he.1, he.2⟩
    · split at h
      · cases h
      · rename_i c1 h1
        obtain ⟨h2, h3⟩ := toEdge_spec f h
        exact ⟨(emove_spec h1 (by simp)).trans h2, h3⟩
end

end TM.Sym

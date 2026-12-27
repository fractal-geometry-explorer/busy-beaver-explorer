import TM.RLE
import TM.KRun

/-!
# Long runs in Lean's kernel from a table of rules

An accelerated simulator that the kernel itself can run far.  A program outside Lean (`tools/py/ruletable/ruletable.py`) finds
a finite table of rules for a machine; here the table is checked once, and then the run only uses rules.

* A **shape** is a state with two stretches of tape, left and right of the head, made of words and of runs `w^n` whose counts `n`
  are left open (the head reads the first cell on its right).
* A **rule** (`Entry`) takes the shape `src` with the counts `a + P·x` (one variable `x` for every count) to the shape `dst` with
  counts that are linear forms in the variables, in at least `st` steps (again a linear form), for all values of
  the variables and whatever the tape is beyond the two stretches (`Good`).  A rule can also ask that it is blank there
  (`eL`, `eR`): so a rule for the whole tape is a rule of this kind too.
* In a tape at hand a word is a number with the cells as binary digits (`Tok.bits`), and a run with a fixed small count is cells
  too, so a tape has one form and is compared by numbers.
* A rule comes from the machine (`How.base`: plain steps, and sweeps over whole runs, `Op`, with the counts as
  linear forms) or is a chain of earlier rules (`How.chain`), where a rule that only moves its counts by fixed amounts can be
  used many times at once.  A counter needs one rule for each digit: to fill `k + 1` digits is a chain of two fills of `k`.
* `Tab.next` picks a rule for the tape at hand and uses it, as often as it can if it can be repeated.  `Tab.Reached.runs`: if this
  leads from the blank tape to a state that has counted `N` steps, the machine makes `N` steps without halting.

Everything the outside program says is checked: a bad table or a bad hint makes a check fail.
-/

namespace TM
namespace RT

open KRun

/-! ## Linear forms -/

/-- A linear form `a + b₁x₁ + b₂x₂ + …`, as the list `[a, b₁, b₂, …]`. -/
abbrev LF := List Nat

def dot : List Nat → List Nat → Nat
  | b :: bs, x :: xs => b * x + dot bs xs
  | _, _ => 0

/-- The value of a form. -/
def ev (x : List Nat) : LF → Nat
  | [] => 0
  | a :: bs => a + dot bs x

@[simp] theorem dot_nil (x : List Nat) : dot [] x = 0 := by cases x <;> rfl
@[simp] theorem dot_nil' (b : List Nat) : dot b [] = 0 := by cases b <;> rfl
@[simp] theorem dot_cons (b x : Nat) (bs xs : List Nat) : dot (b :: bs) (x :: xs) = b * x + dot bs xs := rfl
@[simp] theorem ev_nil (x : List Nat) : ev x [] = 0 := rfl
@[simp] theorem ev_cons (x : List Nat) (a : Nat) (bs : List Nat) : ev x (a :: bs) = a + dot bs x := rfl

def add : LF → LF → LF
  | a :: f, b :: g => Nat.add a b :: add f g
  | [], g => g
  | f, [] => f

theorem dot_add : ∀ (f g x : List Nat), dot (add f g) x = dot f x + dot g x
  | [], g, x => by simp [add]
  | a :: f, [], x => by simp [add]
  | a :: f, b :: g, [] => by simp
  | a :: f, b :: g, x :: xs => by simp only [add, Nat.add_eq, dot_cons, dot_add f g xs, Nat.add_mul]; omega

theorem ev_add (x : List Nat) : ∀ f g : LF, ev x (add f g) = ev x f + ev x g
  | [], g => by simp [add]
  | a :: f, [] => by simp [add]
  | a :: f, b :: g => by simp only [add, Nat.add_eq, ev_cons, dot_add]; omega

def smul (k : Nat) (f : LF) : LF := f.map (Nat.mul k)

theorem dot_smul (k : Nat) : ∀ f x : List Nat, dot (smul k f) x = k * dot f x
  | [], x => by simp [smul]
  | a :: f, [] => by simp
  | a :: f, x :: xs => by
    have := dot_smul k f xs
    simp only [smul, List.map_cons, dot_cons, Nat.mul_eq] at *
    rw [this, Nat.mul_add, Nat.mul_assoc]

theorem ev_smul (k : Nat) (x : List Nat) : ∀ f : LF, ev x (smul k f) = k * ev x f
  | [] => by simp [smul]
  | a :: f => by
    have := dot_smul k f x
    simp only [smul, List.map_cons, ev_cons, Nat.mul_eq] at *
    rw [this, Nat.mul_add]

/-- All coefficients zero. -/
def isZero : List Nat → Bool
  | [] => true
  | a :: f => bif Nat.beq a 0 then isZero f else false

theorem dot_isZero : ∀ (f x : List Nat), isZero f = true → dot f x = 0
  | [], x, _ => by simp
  | a :: f, [], _ => by simp
  | a :: f, x :: xs, h => by
    unfold isZero at h
    cases h0 : Nat.beq a 0 with
    | false => rw [h0] at h; cases h
    | true =>
      rw [h0] at h
      rw [dot_cons, Nat.eq_of_beq_eq_true h0, dot_isZero f xs h, Nat.zero_mul]

theorem ev_isZero (x : List Nat) (f : LF) (h : isZero f = true) : ev x f = 0 := by
  cases f with
  | nil => rfl
  | cons a f =>
    unfold isZero at h
    cases h0 : Nat.beq a 0 with
    | false => rw [h0] at h; cases h
    | true => rw [h0] at h; rw [ev_cons, Nat.eq_of_beq_eq_true h0, dot_isZero f x h]

/-- Difference of two forms, if every coefficient allows it. -/
def sub? : List Nat → List Nat → Option (List Nat)
  | f, [] => some f
  | [], b :: g => bif Nat.beq b 0 then sub? [] g else none
  | a :: f, b :: g =>
    bif Nat.ble b a then
      match sub? f g with
      | none => none
      | some h => some ((a - b) :: h)
    else none

theorem dot_sub? : ∀ (f g h x : List Nat), sub? f g = some h → dot f x = dot h x + dot g x
  | f, [], h, x, e => by simp only [sub?, Option.some.injEq] at e; subst e; simp
  | [], b :: g, h, x, e => by
    unfold sub? at e
    cases h0 : Nat.beq b 0 with
    | false => rw [h0] at e; cases e
    | true =>
      rw [h0] at e
      cases x with
      | nil => simp
      | cons x xs =>
        have h1 := dot_sub? [] g h
        have e1 := h1 xs e
        have e2 := h1 (x :: xs) e
        have hb := Nat.eq_of_beq_eq_true h0
        subst hb
        simp only [dot_nil, dot_cons, Nat.zero_mul] at *
        omega
  | a :: f, b :: g, h, x, e => by
    unfold sub? at e
    cases h0 : Nat.ble b a with
    | false => rw [h0] at e; cases e
    | true =>
      rw [h0] at e
      have hb := Nat.le_of_ble_eq_true h0
      cases h1 : sub? f g with
      | none => rw [h1] at e; cases e
      | some h' =>
        rw [h1] at e
        simp only [Bool.cond_true, Option.some.injEq] at e
        subst e
        cases x with
        | nil => simp
        | cons x xs =>
          have := dot_sub? f g h' xs h1
          have e3 : a * x = (a - b) * x + b * x := by rw [← Nat.add_mul, Nat.sub_add_cancel hb]
          simp only [dot_cons]
          omega

theorem ev_dot (x : List Nat) (f : LF) : ev x f = dot f (1 :: x) := by
  cases f <;> simp

theorem ev_sub? {f g h : LF} (x : List Nat) (e : sub? f g = some h) : ev x f = ev x h + ev x g := by
  simp only [ev_dot]; exact dot_sub? f g h _ e

/-- `P` divides every coefficient. -/
def dvdAll (P : Nat) : List Nat → Bool
  | [] => true
  | b :: bs => bif Nat.beq (Nat.mod b P) 0 then dvdAll P bs else false

theorem dot_div (P : Nat) : ∀ (f x : List Nat), dvdAll P f = true → dot f x = P * dot (f.map (· / P)) x
  | [], x, _ => by simp
  | b :: f, [], _ => by simp
  | b :: f, x :: xs, h => by
    unfold dvdAll at h
    cases h0 : Nat.beq (Nat.mod b P) 0 with
    | false => rw [h0] at h; cases h
    | true =>
      rw [h0] at h
      have e : b = P * (b / P) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true h0))).symm
      simp only [List.map_cons, dot_cons]
      rw [dot_div P f xs h, Nat.mul_add, ← Nat.mul_assoc, ← e]

/-- `Σ bᵢ Xᵢ`, for forms `Xᵢ`. -/
def lin : List Nat → List LF → LF
  | b :: bs, X :: Xs => bif Nat.beq b 0 then lin bs Xs else add (smul b X) (lin bs Xs)
  | _, _ => []

theorem ev_lin (x : List Nat) : ∀ (bs : List Nat) (Xs : List LF), ev x (lin bs Xs) = dot bs (Xs.map (ev x))
  | [], Xs => by simp [lin]
  | b :: bs, [] => by simp [lin]
  | b :: bs, X :: Xs => by
    unfold lin
    cases h0 : Nat.beq b 0 with
    | true => rw [Bool.cond_true, ev_lin x bs Xs, List.map_cons, dot_cons, Nat.eq_of_beq_eq_true h0]; omega
    | false => rw [Bool.cond_false, ev_add, ev_smul, ev_lin x bs Xs, List.map_cons, dot_cons]

/-- A form with forms put for its variables. -/
def subst (Xs : List LF) : LF → LF
  | [] => []
  | a :: bs => add [a] (lin bs Xs)

theorem ev_subst (x : List Nat) (Xs : List LF) (f : LF) : ev x (subst Xs f) = ev (Xs.map (ev x)) f := by
  cases f with
  | nil => rfl
  | cons a bs => simp [subst, ev_add, ev_lin]

/-! ## Words and sides -/

/-- `w` written `P` times. -/
def pw : Nat → List Bool → List Bool
  | 0, _ => []
  | P + 1, w => w ++ pw P w

theorem app_pw (w : List Bool) (s : Tape) : ∀ P, app (pw P w) s = rep P w s
  | 0 => rfl
  | P + 1 => by rw [pw, ← app_app, app_pw w s P, rep_succ]

theorem rep_pw (P : Nat) (w : List Bool) (s : Tape) : ∀ k, rep (P * k) w s = rep k (pw P w) s
  | 0 => rfl
  | k + 1 => by rw [Nat.mul_succ, Nat.add_comm, rep_add, rep_pw P w s k, rep_succ, app_pw]

def eqW : List Bool → List Bool → Bool
  | [], [] => true
  | true :: v, true :: w => eqW v w
  | false :: v, false :: w => eqW v w
  | _, _ => false

theorem eqW_eq : ∀ v w : List Bool, eqW v w = true → v = w
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | true :: _, [], h => by cases h
  | false :: _, [], h => by cases h
  | true :: v, true :: w, h => by rw [eqW_eq v w h]
  | false :: v, false :: w, h => by rw [eqW_eq v w h]
  | true :: _, false :: _, h => by cases h
  | false :: _, true :: _, h => by cases h

/-- `v = u ++ w`: the rest `w`. -/
def strip : List Bool → List Bool → Option (List Bool)
  | [], v => some v
  | true :: u, true :: v => strip u v
  | false :: u, false :: v => strip u v
  | _, _ => none

theorem strip_eq : ∀ u v w : List Bool, strip u v = some w → v = u ++ w
  | [], v, w, h => by cases h; rfl
  | true :: u, true :: v, w, h => by rw [strip_eq u v w h]; rfl
  | false :: u, false :: v, w, h => by rw [strip_eq u v w h]; rfl
  | true :: _, false :: _, _, h => by cases h
  | false :: _, true :: _, _, h => by cases h
  | true :: _, [], _, h => by cases h
  | false :: _, [], _, h => by cases h

def allF : List Bool → Bool
  | [] => true
  | false :: w => allF w
  | true :: _ => false

theorem app_allF : ∀ w : List Bool, allF w = true → app w blank = blank
  | [], _ => rfl
  | false :: w, h => by rw [app_cons, app_allF w h, cons_false_blank]
  | true :: _, h => by cases h

theorem rep_allF (w : List Bool) (h : allF w = true) : ∀ n, rep n w blank = blank
  | 0 => rfl
  | n + 1 => by rw [rep_succ, rep_allF w h n, app_allF w h]

/-- A part of one side of the tape: runs with forms as counts, nearest first. -/
abbrev SSide := List (List Bool × LF)

/-- The tape of a side at `x`, with the tape `Z` behind it. -/
def sden (x : List Nat) (Z : Tape) : SSide → Tape
  | [] => Z
  | (w, n) :: s => rep (ev x n) w (sden x Z s)

@[simp] theorem sden_nil (x : List Nat) (Z : Tape) : sden x Z [] = Z := rfl
@[simp] theorem sden_cons (x : List Nat) (Z : Tape) (w : List Bool) (n : LF) (s : SSide) :
    sden x Z ((w, n) :: s) = rep (ev x n) w (sden x Z s) := rfl

theorem sden_lit (x : List Nat) (Z : Tape) (w : List Bool) (s : SSide) : sden x Z ((w, [1]) :: s) = app w (sden x Z s) := by
  simp

def allBlank : SSide → Bool
  | [] => true
  | (w, n) :: s => (allF w || isZero n) && allBlank s

theorem sden_allBlank (x : List Nat) : ∀ s : SSide, allBlank s = true → sden x blank s = blank
  | [], _ => rfl
  | (w, n) :: s, h => by
    simp only [allBlank, Bool.and_eq_true, Bool.or_eq_true] at h
    rw [sden_cons, sden_allBlank x s h.2]
    rcases h.1 with h | h
    · exact rep_allF w h _
    · rw [ev_isZero x n h]; rfl

def allZero : SSide → Bool
  | [] => true
  | (_, n) :: s => bif isZero n then allZero s else false

theorem sden_allZero (x : List Nat) (Z : Tape) : ∀ s : SSide, allZero s = true → sden x Z s = Z
  | [], _ => rfl
  | (w, n) :: s, h => by
    simp only [allZero] at h
    cases e : isZero n with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; rw [sden_cons, sden_allZero x Z s h, ev_isZero x n e]; rfl

/-- Nothing is left but the tape behind.  With `e`, that tape is blank, and blank cells may be left. -/
def nothing (e : Bool) (p : List Bool) (A : SSide) : Bool :=
  match e, p with
  | true, p => allF p && allBlank A
  | false, [] => allZero A
  | false, _ :: _ => false

theorem nothing_ok (x : List Nat) {Z : Tape} {e : Bool} (hZ : e = true → Z = blank) {p : List Bool} {A : SSide}
    (h : nothing e p A = true) : app p (sden x Z A) = Z := by
  match e, p, h with
  | true, p, h =>
    simp only [nothing, Bool.and_eq_true] at h
    rw [hZ rfl, sden_allBlank x A h.2, app_allF p h.1]
  | false, [], h => exact sden_allZero x Z A h

/-- One copy of a run taken out: the run that stays. -/
def pred? : LF → Option LF
  | (a + 1) :: bs => some (a :: bs)
  | _ => none

theorem ev_pred? (x : List Nat) {n m : LF} (h : pred? n = some m) : ev x n = ev x m + 1 := by
  match n, h with
  | (a + 1) :: bs, h => cases h; simp; omega

/-- `pred?`, when no cells are in front. -/
def last : List Bool → LF → Option LF
  | [], n => pred? n
  | _ :: _, _ => none

/-- Do the cells `p` and the side `A` spell the same tape as `q` and `B`, for all values of the variables?  With `cl`, the tape
behind both is blank. -/
def same (cl : Bool) : Nat → List Bool → SSide → List Bool → SSide → Bool
  | 0, _, _, _, _ => false
  | f + 1, a :: p, A, b :: q, B => bif (a == b) then same cl f p A q B else false
  | f + 1, [], A, b :: q, B => same cl f (b :: q) B [] A
  | _ + 1, p, A, [], [] => nothing cl p A
  | f + 1, p, [], [], (w', n') :: B =>
    bif isZero n' then same cl f p [] [] B else
    match pred? n' with
    | some m' => same cl f p [] w' ((w', m') :: B)
    | none => false
  | f + 1, p, (w, n) :: A, [], (w', n') :: B =>
    bif isZero n' then same cl f p ((w, n) :: A) [] B else
    bif isZero n then same cl f p A [] ((w', n') :: B) else
    match bif eqW (p ++ w) (w' ++ p) then sub? n n' else none with
    | some m => same cl f p ((w, m) :: A) [] B
    | none =>
    match bif eqW (p ++ w) (w' ++ p) then sub? n' n else none with
    | some m' => same cl f p A [] ((w', m') :: B)
    | none =>
    match pred? n' with
    | some m' => same cl f p ((w, n) :: A) w' ((w', m') :: B)
    | none =>
    match last p n with
    | some m => same cl f w ((w, m) :: A) [] ((w', n') :: B)
    | none => false

theorem rot_step (p w w' : List Bool) (h : p ++ w = w' ++ p) (k : Nat) (s : Tape) :
    app p (rep k w s) = rep k w' (app p s) := rep_rotate k p w w' h s

theorem same_ok (x : List Nat) {Z : Tape} {cl : Bool} (hZ : cl = true → Z = blank) : ∀ (f : Nat) (p : List Bool) (A : SSide) (q : List Bool) (B : SSide),
    same cl f p A q B = true → app p (sden x Z A) = app q (sden x Z B) := by
  intro f
  induction f with
  | zero => intro p A q B h; simp [same] at h
  | succ f ih =>
    intro p A q B h
    match p, A, q, B, h with
    | a :: p, A, b :: q, B, h =>
      unfold same at h
      cases e : a == b with
      | false => rw [e] at h; cases h
      | true => rw [e] at h; rw [eq_of_beq e, app_cons, app_cons, ih p A q B h]
    | [], A, b :: q, B, h =>
      simp only [same] at h
      exact (ih _ _ _ _ h).symm
    | p, A, [], [], h =>
      have h' : nothing cl p A = true := by cases p <;> simpa only [same] using h
      exact nothing_ok x hZ h'
    | p, [], [], (w', n') :: B, h =>
      have h' : (bif isZero n' then same cl f p [] [] B else
        match pred? n' with
        | some m' => same cl f p [] w' ((w', m') :: B)
        | none => false) = true := by cases p <;> simpa only [same] using h
      cases e : isZero n' with
      | true =>
        rw [e] at h'
        rw [ih _ _ _ _ h', sden_cons, ev_isZero x n' e, rep_zero]
      | false =>
        rw [e] at h'
        simp only [Bool.cond_false] at h'
        cases e2 : pred? n' with
        | none => rw [e2] at h'; cases h'
        | some m' =>
          rw [e2] at h'
          rw [ih _ _ _ _ h', sden_cons, sden_cons, ev_pred? x e2, rep_succ, app_nil]
    | p, (w, n) :: A, [], (w', n') :: B, h =>
      have h' : (bif isZero n' then same cl f p ((w, n) :: A) [] B else
        bif isZero n then same cl f p A [] ((w', n') :: B) else
        match bif eqW (p ++ w) (w' ++ p) then sub? n n' else none with
        | some m => same cl f p ((w, m) :: A) [] B
        | none =>
        match bif eqW (p ++ w) (w' ++ p) then sub? n' n else none with
        | some m' => same cl f p A [] ((w', m') :: B)
        | none =>
        match pred? n' with
        | some m' => same cl f p ((w, n) :: A) w' ((w', m') :: B)
        | none =>
        match last p n with
        | some m => same cl f w ((w, m) :: A) [] ((w', n') :: B)
        | none => false) = true := by cases p <;> simpa only [same] using h
      cases e : isZero n' with
      | true =>
        rw [e] at h'
        rw [ih _ _ _ _ h', sden_cons x Z w', ev_isZero x n' e, rep_zero]
      | false =>
        rw [e] at h'
        simp only [Bool.cond_false] at h'
        cases e0 : isZero n with
        | true =>
          rw [e0] at h'
          rw [← ih _ _ _ _ h', sden_cons x Z w, ev_isZero x n e0, rep_zero]
        | false =>
        rw [e0] at h'
        simp only [Bool.cond_false] at h'
        cases e1 : (bif eqW (p ++ w) (w' ++ p) then sub? n n' else none) with
        | some m =>
          rw [e1] at h'
          simp only at h'
          cases ew : eqW (p ++ w) (w' ++ p) with
          | false => rw [ew] at e1; cases e1
          | true =>
            rw [ew] at e1
            have := ih _ _ _ _ h'
            rw [sden_cons, ev_sub? x e1, Nat.add_comm, rep_add, rot_step p w w' (eqW_eq _ _ ew), app_nil, sden_cons,
              ← sden_cons x Z w m, this, app_nil]
        | none =>
          rw [e1] at h'
          simp only at h'
          cases e3 : (bif eqW (p ++ w) (w' ++ p) then sub? n' n else none) with
          | some m' =>
            rw [e3] at h'
            simp only at h'
            cases ew : eqW (p ++ w) (w' ++ p) with
            | false => rw [ew] at e3; cases e3
            | true =>
              rw [ew] at e3
              have := ih _ _ _ _ h'
              rw [sden_cons, rot_step p w w' (eqW_eq _ _ ew), this, app_nil, app_nil, sden_cons, sden_cons,
                ev_sub? x e3, Nat.add_comm, rep_add]
          | none =>
            rw [e3] at h'
            simp only at h'
            cases e2 : pred? n' with
            | some m' =>
              rw [e2] at h'
              rw [ih _ _ _ _ h', app_nil, sden_cons, sden_cons, ev_pred? x e2, rep_succ]
            | none =>
              rw [e2] at h'
              simp only at h'
              cases e4 : last p n with
              | none => rw [e4] at h'; cases h'
              | some m =>
                rw [e4] at h'
                cases p with
                | cons a p => cases e4
                | nil =>
                  have := ih _ _ _ _ h'
                  rw [app_nil] at this ⊢
                  rw [← this, sden_cons, sden_cons, ev_pred? x e4, rep_succ]
                  rfl

/-! ## The machine on families of tapes -/

section
variable {Q : Type}

/-- A family of configurations: left run list, left cells (nearest first), right cells (the head on the first), right run
list, state. -/
structure Fam (Q : Type) where
  L : SSide
  l : List Bool
  r : List Bool
  R : SSide
  q : Q

/-- The configuration at `x`, with the tapes `Y` and `Z` behind the two sides. -/
def Fam.den (x : List Nat) (Y Z : Tape) (c : Fam Q) : Cfg Q := ⟨app c.l (sden x Y c.L), app c.r (sden x Z c.R), c.q⟩

/-- Sweeping over `P` copies of `w` ahead: with the cells `u` behind the head (`right`), or from the head on when the sweep goes
left, the head comes out in the same state behind the same `u`, and leaves `v^m`. -/
structure Sweep (Q : Type) where
  right : Bool
  q : Q
  w : List Bool
  u : List Bool
  P : Nat
  v : List Bool
  m : Nat
  st : Nat

/-- The hints for one rule. -/
inductive Op where
  /-- `n` steps in the cells at hand. -/
  | plain (n : Nat)
  /-- Take a copy of the nearest run (or some blank cells) to the cells at hand. -/
  | fetchL | fetchR
  /-- Sweep number `i`. -/
  | sweep (i : Nat)
  /-- Keep `k` cells at hand and write the tape behind them as `s` followed by the old runs from number `m` on. -/
  | packL (k m : Nat) (s : SSide)
  | packR (k m : Nat) (s : SSide)
  deriving Inhabited

variable [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q))

def b8 : List Bool := [false, false, false, false, false, false, false, false]

/-- One copy of the nearest run; with `e`, there are blank cells behind the last one. -/
def fetch (e : Bool) (l : List Bool) : SSide → Option (List Bool × SSide)
  | [] => bif e then some (l ++ b8, []) else none
  | (w, n) :: L =>
    bif isZero n then some (l, L) else
    match pred? n with
    | none => none
    | some m => bif isZero m then some (l ++ w, L) else some (l ++ w, (w, m) :: L)

theorem fetch_ok (x : List Nat) {Z : Tape} {cl : Bool} (hZ : cl = true → Z = blank) {l l' : List Bool} {L L' : SSide}
    (h : fetch cl l L = some (l', L')) :
    app l (sden x Z L) = app l' (sden x Z L') := by
  cases L with
  | nil =>
    cases cl with
    | false => cases h
    | true => cases h; rw [← app_app, sden_nil, hZ rfl, app_allF b8 rfl]
  | cons it L =>
    obtain ⟨w, n⟩ := it
    simp only [fetch] at h
    cases e : isZero n with
    | true => rw [e] at h; cases h; rw [sden_cons, ev_isZero x n e, rep_zero]
    | false =>
      rw [e] at h
      simp only [Bool.cond_false] at h
      cases e2 : pred? n with
      | none => rw [e2] at h; cases h
      | some m =>
        rw [e2] at h
        simp only at h
        cases e3 : isZero m with
        | true =>
          rw [e3] at h; cases h
          rw [sden_cons, ev_pred? x e2, ev_isZero x m e3, ← app_app]; rfl
        | false =>
          rw [e3] at h; cases h
          rw [sden_cons, ev_pred? x e2, rep_succ, app_app, sden_cons]

/-- The sweep is what the machine does. -/
def Sweep.ok (s : Sweep Q) : Bool :=
  match s.right with
  | true => decide (bsteps δ s.st (s.u, pw s.P s.w, s.q) = some (s.u ++ pw s.m s.v, [], s.q))
  | false => decide (bsteps δ s.st (pw s.P s.w, s.u, s.q) = some ([], s.u ++ pw s.m s.v, s.q))

/-- Split the count `n` of a run for sweeps of `P` copies: how many sweeps, and the copies left. -/
def split (P : Nat) : LF → Option (LF × Nat)
  | [] => none
  | a :: bs => bif dvdAll P bs then some ((a / P) :: bs.map (· / P), a % P) else none

theorem split_ok (x : List Nat) {P : Nat} {n k : LF} {r : Nat} (h : split P n = some (k, r)) :
    ev x n = P * ev x k + r := by
  cases n with
  | nil => cases h
  | cons a bs =>
    simp only [split] at h
    cases e : dvdAll P bs with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h; cases h
      have := Nat.div_add_mod a P
      rw [ev_cons, ev_cons, dot_div P bs x e, Nat.mul_add]
      omega

def consLit (w : List Bool) (S : SSide) : SSide :=
  match w with
  | [] => S
  | _ => (w, [1]) :: S

theorem sden_consLit (x : List Nat) (Z : Tape) (w : List Bool) (S : SSide) : sden x Z (consLit w S) = app w (sden x Z S) := by
  cases w with
  | nil => rfl
  | cons a w => exact sden_lit x Z _ S

def consRun (w : List Bool) (r : Nat) (S : SSide) : SSide := bif r == 0 then S else (w, [r]) :: S

theorem sden_consRun (x : List Nat) (Z : Tape) (w : List Bool) (r : Nat) (S : SSide) :
    sden x Z (consRun w r S) = rep r w (sden x Z S) := by
  unfold consRun
  cases e : r == 0 with
  | true => rw [eq_of_beq e]; rfl
  | false => simp

/-- A sweep, with the head at the edge of the run ahead: the runs ahead, the cells and runs behind; the result, with the steps. -/
def sweepOver (s : Sweep Q) (ahead : SSide) (b : List Bool) (behind : SSide) : Option (SSide × List Bool × SSide × LF) :=
  match ahead with
  | [] => none
  | (w, n) :: A =>
    bif eqW s.w w then
      match strip s.u b, split s.P n with
      | some rest, some (k, r) => some (consRun w r A, s.u, (s.v, smul s.m k) :: consLit rest behind, smul s.st k)
      | _, _ => none
    else none

omit [DecidableEq Q] in
theorem sweepOver_ok (x : List Nat) (Z Z' : Tape) {s : Sweep Q} {A A' B B' : SSide} {b b' : List Bool} {t : LF}
    (h : sweepOver s A b B = some (A', b', B', t)) :
    ∃ (k : Nat) (X Y : Tape), sden x Z A = rep k (pw s.P s.w) X ∧ app b (sden x Z' B) = app s.u Y ∧ sden x Z A' = X ∧
      app b' (sden x Z' B') = app s.u (rep k (pw s.m s.v) Y) ∧ ev x t = k * s.st := by
  cases A with
  | nil => cases h
  | cons it A =>
    obtain ⟨w, n⟩ := it
    simp only [sweepOver] at h
    cases e : eqW s.w w with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      simp only [Bool.cond_true] at h
      cases e1 : strip s.u b with
      | none => rw [e1] at h; cases h
      | some rest =>
        cases e2 : split s.P n with
        | none => rw [e1, e2] at h; cases h
        | some kr =>
          obtain ⟨k, r⟩ := kr
          rw [e1, e2] at h
          cases h
          have ew := eqW_eq _ _ e
          subst ew
          refine ⟨ev x k, rep r s.w (sden x Z A), app rest (sden x Z' B), ?_, ?_, ?_, ?_, ?_⟩
          · rw [sden_cons, split_ok x e2, rep_add, rep_pw]
          · rw [strip_eq _ _ _ e1, app_app]
          · rw [sden_consRun]
          · rw [sden_cons, sden_consLit, ev_smul, rep_pw]
          · rw [ev_smul, Nat.mul_comm]

theorem sweep_right {s : Sweep Q} (h : s.ok δ = true) (hr : s.right = true) (k : Nat) (L R : Tape) :
    steps δ (k * s.st) ⟨app s.u L, rep k (pw s.P s.w) R, s.q⟩ = some ⟨app s.u (rep k (pw s.m s.v) L), R, s.q⟩ := by
  unfold Sweep.ok at h
  rw [hr] at h
  have hb := of_decide_eq_true h
  exact cross_r δ (fun L R => by
    have := bsteps_spec δ _ hb L R
    rwa [app_nil, ← app_app] at this) k L R

theorem sweep_left {s : Sweep Q} (h : s.ok δ = true) (hr : s.right = false) (k : Nat) (L R : Tape) :
    steps δ (k * s.st) ⟨rep k (pw s.P s.w) L, app s.u R, s.q⟩ = some ⟨L, app s.u (rep k (pw s.m s.v) R), s.q⟩ := by
  unfold Sweep.ok at h
  rw [hr] at h
  have hb := of_decide_eq_true h
  exact cross_l δ (fun L R => by
    have := bsteps_spec δ _ hb L R
    rwa [app_nil, ← app_app] at this) k L R

def nth {α : Type} : Nat → List α → Option α
  | _, [] => none
  | 0, a :: _ => some a
  | n + 1, _ :: l => nth n l

theorem nth_mem {α : Type} : ∀ (n : Nat) (l : List α) (a : α), nth n l = some a → a ∈ l
  | _, [], _, h => by simp [nth] at h
  | 0, _ :: _, _, h => by cases h; exact List.mem_cons_self
  | n + 1, _ :: l, a, h => List.mem_cons_of_mem _ (nth_mem n l a h)

/-- Repack one side: keep `k` cells at hand. -/
def pack (e : Bool) (k m : Nat) (s : SSide) (l : List Bool) (L : SSide) : Option (List Bool × SSide) :=
  let L' := s ++ L.drop m
  bif same e 100000 [] ((l.drop k, [1]) :: L) [] L' then some (l.take k, L') else none

theorem pack_ok (x : List Nat) {Z : Tape} {cl : Bool} (hZ : cl = true → Z = blank) {k m : Nat} {s : SSide} {l l' : List Bool} {L L' : SSide}
    (h : pack cl k m s l L = some (l', L')) : app l (sden x Z L) = app l' (sden x Z L') := by
  unfold pack at h
  generalize 100000 = f at h
  cases e : same cl f [] ((l.drop k, [1]) :: L) [] (s ++ L.drop m) with
  | false => simp only [e] at h; cases h
  | true =>
    simp only [e] at h
    cases h
    have := same_ok x hZ f _ _ _ _ e
    rw [app_nil, app_nil, sden_lit] at this
    rw [← this, app_app, List.take_append_drop]

/-- One hint, checked: the new family and the steps.  With `eL`, the tape behind the left side is blank, and `eR` the same on the
right. -/
def Op.run (eL eR : Bool) (sw : List (Sweep Q)) (o : Op) (c : Fam Q) : Option (Fam Q × LF) :=
  match o with
  | .plain n =>
    match bsteps δ n (c.l, c.r, c.q) with
    | none => none
    | some (l, r, q) => some (⟨c.L, l, r, c.R, q⟩, [n])
  | .fetchL =>
    match fetch eL c.l c.L with
    | none => none
    | some (l, L) => some (⟨L, l, c.r, c.R, c.q⟩, [])
  | .fetchR =>
    match fetch eR c.r c.R with
    | none => none
    | some (r, R) => some (⟨c.L, c.l, r, R, c.q⟩, [])
  | .packL k m s =>
    match pack eL k m s c.l c.L with
    | none => none
    | some (l, L) => some (⟨L, l, c.r, c.R, c.q⟩, [])
  | .packR k m s =>
    match pack eR k m s c.r c.R with
    | none => none
    | some (r, R) => some (⟨c.L, c.l, r, R, c.q⟩, [])
  | .sweep i =>
    match nth i sw with
    | none => none
    | some s =>
      bif decide (s.q = c.q) then
        match s.right, c.l, c.r with
        | true, l, [] =>
          match sweepOver s c.R l c.L with
          | none => none
          | some (R, l, L, t) => some (⟨L, l, [], R, c.q⟩, t)
        | false, [], r =>
          match sweepOver s c.L r c.R with
          | none => none
          | some (L, r, R, t) => some (⟨L, [], r, R, c.q⟩, t)
        | _, _, _ => none
      else none

variable {δ}

theorem Op.run_ok {eL eR : Bool} {Y Z : Tape} (hL : eL = true → Y = blank) (hR : eR = true → Z = blank)
    {sw : List (Sweep Q)} (hs : ∀ s ∈ sw, s.ok δ = true) {o : Op} {c c' : Fam Q} {t : LF}
    (h : o.run δ eL eR sw c = some (c', t)) (x : List Nat) : steps δ (ev x t) (c.den x Y Z) = some (c'.den x Y Z) := by
  obtain ⟨L, l, r, R, q⟩ := c
  cases o with
  | plain n =>
    simp only [Op.run] at h
    cases e : bsteps δ n (l, r, q) with
    | none => rw [e] at h; cases h
    | some c1 =>
      obtain ⟨l1, r1, q1⟩ := c1
      rw [e] at h; cases h
      exact bsteps_spec δ n e _ _
  | fetchL =>
    simp only [Op.run] at h
    cases e : fetch eL l L with
    | none => rw [e] at h; cases h
    | some c1 => rw [e] at h; cases h; simp only [Fam.den, fetch_ok x hL e]; rfl
  | fetchR =>
    simp only [Op.run] at h
    cases e : fetch eR r R with
    | none => rw [e] at h; cases h
    | some c1 => rw [e] at h; cases h; simp only [Fam.den, fetch_ok x hR e]; rfl
  | packL k m s =>
    simp only [Op.run] at h
    cases e : pack eL k m s l L with
    | none => rw [e] at h; cases h
    | some c1 => rw [e] at h; cases h; simp only [Fam.den, pack_ok x hL e]; rfl
  | packR k m s =>
    simp only [Op.run] at h
    cases e : pack eR k m s r R with
    | none => rw [e] at h; cases h
    | some c1 => rw [e] at h; cases h; simp only [Fam.den, pack_ok x hR e]; rfl
  | sweep i =>
    simp only [Op.run] at h
    cases e : nth i sw with
    | none => rw [e] at h; cases h
    | some s =>
      rw [e] at h
      have hok := hs s (nth_mem _ _ _ e)
      simp only at h
      cases eq : decide (s.q = q) with
      | false => rw [eq] at h; cases h
      | true =>
        rw [eq] at h
        have hq := of_decide_eq_true eq
        subst hq
        simp only [Bool.cond_true] at h
        cases er : s.right with
        | true =>
          rw [er] at h
          cases r with
          | cons a r => cases h
          | nil =>
            simp only at h
            cases e2 : sweepOver s R l L with
            | none => rw [e2] at h; cases h
            | some c1 =>
              obtain ⟨R1, l1, L1, t1⟩ := c1
              rw [e2] at h; cases h
              obtain ⟨k, V, W, h1, h2, h3, h4, h5⟩ := sweepOver_ok x Z Y e2
              simp only [Fam.den, app_nil, h1, h2, h3, h4, h5]
              exact sweep_right δ hok er k W V
        | false =>
          rw [er] at h
          cases l with
          | cons a l => cases h
          | nil =>
            simp only at h
            cases e2 : sweepOver s L r R with
            | none => rw [e2] at h; cases h
            | some c1 =>
              obtain ⟨L1, r1, R1, t1⟩ := c1
              rw [e2] at h; cases h
              obtain ⟨k, V, W, h1, h2, h3, h4, h5⟩ := sweepOver_ok x Y Z e2
              simp only [Fam.den, app_nil, h1, h2, h3, h4, h5]
              exact sweep_left δ hok er k V W

variable (δ)

def runOps (eL eR : Bool) (sw : List (Sweep Q)) : List Op → Fam Q → LF → Option (Fam Q × LF)
  | [], c, t => some (c, t)
  | o :: os, c, t =>
    match o.run δ eL eR sw c with
    | none => none
    | some (c', t') => runOps eL eR sw os c' (add t t')

variable {δ}

theorem runOps_ok {eL eR : Bool} {Y Z : Tape} (hL : eL = true → Y = blank) (hR : eR = true → Z = blank)
    {sw : List (Sweep Q)} (hs : ∀ s ∈ sw, s.ok δ = true) (x : List Nat) {c0 : Cfg Q} :
    ∀ (os : List Op) (c c' : Fam Q) (t t' : LF), steps δ (ev x t) c0 = some (c.den x Y Z) →
      runOps δ eL eR sw os c t = some (c', t') → steps δ (ev x t') c0 = some (c'.den x Y Z)
  | [], c, c', t, t', h0, h => by cases h; exact h0
  | o :: os, c, c', t, t', h0, h => by
    unfold runOps at h
    cases e : o.run δ eL eR sw c with
    | none => rw [e] at h; cases h
    | some c1 =>
      obtain ⟨c1, t1⟩ := c1
      rw [e] at h
      refine runOps_ok hL hR hs x os c1 c' _ t' ?_ h
      rw [ev_add]
      exact steps_seq δ h0 (Op.run_ok hL hR hs e x)

end

/-! ## Shapes, rules and tables -/

/-- A finite map from numbers, as a search tree. -/
inductive Tree (α : Type) where
  | leaf (a : α)
  | node (m : Nat) (l r : Tree α)

def Tree.get {α : Type} : Tree α → Nat → α
  | .leaf a, _ => a
  | .node m l r, i => bif Nat.blt i m then l.get i else r.get i

/-- The `n` cells that the binary digits of `b` spell, the lowest digit first. -/
def cells : Nat → Nat → List Bool
  | 0, _ => []
  | n + 1, b => Nat.beq (Nat.mod b 2) 1 :: force (Nat.div b 2) (cells n)

theorem cells_succ (n b : Nat) : cells (n + 1) b = Nat.beq (b % 2) 1 :: cells n (b / 2) := by
  rw [cells, force_eq]; rfl

theorem cells_mod : ∀ n b : Nat, cells n (b % 2 ^ n) = cells n b
  | 0, _ => rfl
  | n + 1, b => by
    have h1 : b % 2 ^ (n + 1) % 2 = b % 2 := Nat.mod_mod_of_dvd b ⟨2 ^ n, by rw [Nat.pow_succ, Nat.mul_comm]⟩
    have h2 : b % 2 ^ (n + 1) / 2 = b / 2 % 2 ^ n := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.mod_mul_right_div_self]
    rw [cells_succ, cells_succ, h1, h2, cells_mod n]

theorem cells_add : ∀ n m b : Nat, cells (n + m) b = cells n b ++ cells m (b / 2 ^ n)
  | 0, m, b => by simp [cells]
  | n + 1, m, b => by
    rw [show n + 1 + m = n + m + 1 by omega, cells_succ, cells_succ, cells_add n m, Nat.div_div_eq_div_mul, List.cons_append,
      Nat.pow_succ, Nat.mul_comm 2]

/-- A piece of a shape: `(n, b, false)` is the word `cells n b`, `(n, b, true)` a run of it with an open count. -/
abbrev Item := Nat × Nat × Bool

/-- A shape: the state and the two sides, nearest first. -/
structure Shape (Q : Type) where
  q : Q
  L : List Item
  R : List Item

/-- Put counts into a side; the counts that are left go to the other side. -/
def fill {α : Type} (one zero : α) : List Item → List α → List (List Bool × α) × List α
  | [], fs => ([], fs)
  | (n, b, false) :: t, fs => ((cells n b, one) :: (fill one zero t fs).1, (fill one zero t fs).2)
  | (n, b, true) :: t, f :: fs => ((cells n b, f) :: (fill one zero t fs).1, (fill one zero t fs).2)
  | (n, b, true) :: t, [] => ((cells n b, zero) :: (fill one zero t []).1, (fill one zero t []).2)

/-- Runs with numbers as counts, with the tape `Z` behind them. -/
def rden (Z : Tape) : List (List Bool × Nat) → Tape
  | [] => Z
  | (w, n) :: s => rep n w (rden Z s)

@[simp] theorem rden_nil (Z : Tape) : rden Z [] = Z := rfl
@[simp] theorem rden_cons (Z : Tape) (w : List Bool) (n : Nat) (s : List (List Bool × Nat)) :
    rden Z ((w, n) :: s) = rep n w (rden Z s) := rfl

theorem fill_ev (x : List Nat) (Z : Tape) : ∀ (t : List Item) (fs : List LF),
    rden Z (fill 1 0 t (fs.map (ev x))).1 = sden x Z (fill [1] [] t fs).1 ∧
      (fill 1 0 t (fs.map (ev x))).2 = (fill [1] [] t fs).2.map (ev x)
  | [], fs => ⟨rfl, rfl⟩
  | (n, b, false) :: t, fs => by
    have h := fill_ev x Z t fs
    simp only [fill, rden_cons, sden_cons, h.1, h.2, ev_cons, dot_nil]
    exact ⟨by first | trivial | rfl, by first | trivial | rfl⟩
  | (n, b, true) :: t, f :: fs => by
    have h := fill_ev x Z t fs
    simp only [List.map_cons, fill, rden_cons, sden_cons, h.1, h.2]
    exact ⟨by first | trivial | rfl, by first | trivial | rfl⟩
  | (n, b, true) :: t, [] => by
    have h := fill_ev x Z t []
    simp only [List.map_nil] at h
    simp only [List.map_nil, fill, rden_cons, sden_cons, h.1, h.2]
    exact ⟨by first | trivial | rfl, by first | trivial | rfl⟩

/-- The configuration of a shape with counts, with the tapes `Y` and `Z` behind the two sides. -/
def Shape.cfg {Q : Type} (s : Shape Q) (Y Z : Tape) (cs : List Nat) : Cfg Q :=
  ⟨rden Y (fill 1 0 s.L cs).1, rden Z (fill 1 0 s.R (fill 1 0 s.L cs).2).1, s.q⟩

/-- The family of a shape with forms as counts. -/
def Shape.fam {Q : Type} (s : Shape Q) (fs : List LF) : Fam Q :=
  ⟨(fill [1] [] s.L fs).1, [], [], (fill [1] [] s.R (fill [1] [] s.L fs).2).1, s.q⟩

theorem Shape.fam_den {Q : Type} (s : Shape Q) (fs : List LF) (x : List Nat) (Y Z : Tape) :
    (s.fam fs).den x Y Z = s.cfg Y Z (fs.map (ev x)) := by
  have h1 := fill_ev x Y s.L fs
  have h2 := fill_ev x Z s.R (fill [1] [] s.L fs).2
  simp only [Shape.fam, Shape.cfg, Fam.den, app_nil, h1.1, h1.2, h2.1]

/-- Where a rule comes from: the machine, or a chain of earlier rules (by number; with `some j`, the rule is used `j` times and
once more). -/
inductive How where
  | base (ops : List Op)
  | chain (l : List (Nat × Option LF))
  deriving Inhabited

/-- A rule: the shape `src` with counts `a + P·x` goes to the shape `dst` with counts `G`, in at least `st` steps, whatever the tape
is behind the two sides; with `eL` (`eR`), only if the tape behind the left (right) side is blank.  If `D` is not empty, the rule
can be repeated: `x` goes to `x + i - d`. -/
structure Entry where
  src : Nat
  eL : Bool
  eR : Bool
  F : List (Nat × Nat)
  dst : Nat
  G : List LF
  st : LF
  D : List (Nat × Nat)
  how : How
  deriving Inhabited

/-- `k e`, with `e` worked out first (for the kernel). -/
def Entry.look {α : Type} (e : Entry) (k : Entry → α) : α :=
  match e with
  | ⟨src, eL, eR, F, dst, G, st, D, how⟩ => k ⟨src, eL, eR, F, dst, G, st, D, how⟩

@[simp] theorem Entry.look_eq {α : Type} (e : Entry) (k : Entry → α) : e.look k = k e := rfl

/-- The counts `a + P·x`. -/
def inst : List (Nat × Nat) → List Nat → List Nat
  | [], _ => []
  | (a, P) :: F, x => (a + P * x.headD 0) :: inst F x.tail

/-- The same as forms, the first one in variable number `n`. -/
def vars : Nat → List (Nat × Nat) → List LF
  | _, [] => []
  | n, (a, P) :: F => (a :: (List.replicate n 0 ++ [P])) :: vars (n + 1) F

theorem dot_var (P : Nat) : ∀ (n : Nat) (x : List Nat), dot (List.replicate n 0 ++ [P]) x = P * (x.drop n).headD 0
  | 0, [] => by simp
  | 0, x :: xs => by simp
  | n + 1, [] => by simp
  | n + 1, x :: xs => by
    rw [List.replicate_succ, List.cons_append, dot_cons, dot_var P n xs, List.drop_succ_cons]; omega

theorem vars_ev (x : List Nat) : ∀ (F : List (Nat × Nat)) (n : Nat), (vars n F).map (ev x) = inst F (x.drop n)
  | [], _ => rfl
  | (a, P) :: F, n => by
    simp only [vars, List.map_cons, ev_cons, inst, dot_var, vars_ev x F (n + 1), List.tail_drop]

/-- The values of the variables that give the counts `gs`. -/
def solve1 (a P : Nat) : LF → Option LF
  | [] => none
  | c :: bs =>
    bif Nat.beq P 0 then (bif Nat.beq c a then (bif isZero bs then some [] else none) else none) else
    bif Nat.ble a c then
      bif Nat.beq (Nat.mod (Nat.sub c a) P) 0 then
        bif dvdAll P bs then some (Nat.div (Nat.sub c a) P :: bs.map (· / P)) else none
      else none
    else none

theorem solve1_ok (x : List Nat) {a P : Nat} {g X : LF} (h : solve1 a P g = some X) : ev x g = a + P * ev x X := by
  cases g with
  | nil => cases h
  | cons c bs =>
    simp only [solve1] at h
    cases e : Nat.beq P 0 with
    | true =>
      rw [e] at h
      cases e1 : Nat.beq c a with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1] at h
        cases e2 : isZero bs with
        | false => rw [e2] at h; cases h
        | true =>
          rw [e2] at h; cases h
          rw [ev_cons, dot_isZero bs x e2, Nat.eq_of_beq_eq_true e1]; simp
    | false =>
      rw [e] at h
      cases e1 : Nat.ble a c with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1] at h
        cases e2 : Nat.beq (Nat.mod (Nat.sub c a) P) 0 with
        | false => rw [e2] at h; cases h
        | true =>
          rw [e2] at h
          cases e3 : dvdAll P bs with
          | false => rw [e3] at h; cases h
          | true =>
            rw [e3] at h; cases h
            have h1 := Nat.le_of_ble_eq_true e1
            have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true e2))
            rw [ev_cons, ev_cons, dot_div P bs x e3, Nat.mul_add]
            have h3 : P * Nat.div (Nat.sub c a) P = c - a := h2
            rw [h3]
            omega

def solve : List (Nat × Nat) → List LF → Option (List LF)
  | [], [] => some []
  | (a, P) :: F, g :: gs =>
    match solve1 a P g with
    | none => none
    | some X =>
      match solve F gs with
      | none => none
      | some Xs => some (X :: Xs)
  | _, _ => none

theorem solve_ok (x : List Nat) : ∀ (F : List (Nat × Nat)) (gs Xs : List LF), solve F gs = some Xs →
    gs.map (ev x) = inst F (Xs.map (ev x))
  | [], [], Xs, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | (a, P) :: F, g :: gs, Xs, h => by
    simp only [solve] at h
    cases e : solve1 a P g with
    | none => rw [e] at h; cases h
    | some X =>
      rw [e] at h
      cases e1 : solve F gs with
      | none => rw [e1] at h; cases h
      | some Ys =>
        rw [e1] at h; cases h
        simp only [List.map_cons, inst, List.headD_cons, List.tail_cons]
        rw [solve1_ok x e, solve_ok x F gs Ys e1]

/-- After `p` uses with `q` to go. -/
def at_ : List (Nat × Nat) → List Nat → Nat → Nat → List Nat
  | (i, d) :: D, l :: ls, p, q => (l + p * i + q * d) :: at_ D ls p q
  | _, _, _, _ => []

theorem dot_at (p q : Nat) : ∀ (D : List (Nat × Nat)) (low f : List Nat), low.length = D.length →
    dot f low ≤ dot f (at_ D low p q)
  | [], [], f, _ => by simp
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | (i, d) :: D, l :: ls, [], _ => by simp
  | (i, d) :: D, l :: ls, b :: f, h => by
    have := dot_at p q D ls f (by simpa using h)
    have h2 : b * l ≤ b * (l + p * i + q * d) := Nat.mul_le_mul_left _ (by omega)
    simp only [at_, dot_cons]; omega

theorem ev_at (p q : Nat) (D : List (Nat × Nat)) (low : List Nat) (f : LF) (h : low.length = D.length) :
    ev low f ≤ ev (at_ D low p q) f := by
  cases f with
  | nil => simp
  | cons a f => have := dot_at p q D low f h; simp only [ev_cons]; omega

def eqN : List Nat → List Nat → Bool
  | [], [] => true
  | a :: f, b :: g => bif a == b then eqN f g else false
  | _, _ => false

theorem eqN_eq : ∀ f g : List Nat, eqN f g = true → f = g
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | a :: f, b :: g, h => by
    simp only [eqN] at h
    cases e : a == b with
    | false => rw [e] at h; cases h
    | true => rw [e] at h; rw [eq_of_beq e, eqN_eq f g h]

/-- The counts `G` are the counts `F` with `x + i - d` for `x`. -/
def moves : Nat → List (Nat × Nat) → List (Nat × Nat) → List LF → Bool
  | _, [], [], [] => true
  | n, (a, P) :: F, (i, d) :: D, (c :: g) :: G =>
    bif c + P * d == a + P * i then
      bif eqN g (List.replicate n 0 ++ [P]) then moves (n + 1) F D G else false
    else false
  | _, _, _, _ => false

theorem moves_ok (x : List Nat) (p q : Nat) : ∀ (n : Nat) (F D : List (Nat × Nat)) (G : List LF) (low : List Nat),
    moves n F D G = true → low.length = D.length → x.drop n = at_ D low p (q + 1) →
      G.map (ev x) = inst F (at_ D low (p + 1) q)
  | _, [], [], [], _, _, _, _ => rfl
  | n, (a, P) :: F, (i, d) :: D, (c :: g) :: G, l :: ls, h, hl, hx => by
    simp only [moves] at h
    cases e : c + P * d == a + P * i with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      cases e1 : eqN g (List.replicate n 0 ++ [P]) with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1] at h
        have ih := moves_ok x p q (n + 1) F D G ls h (by simpa using hl)
          (by rw [← List.tail_drop, hx]; rfl)
        have h0 := eq_of_beq e
        simp only [List.map_cons, ev_cons, inst, at_, List.headD_cons, List.tail_cons]
        rw [ih, eqN_eq _ _ e1, dot_var, hx]
        simp only [at_, List.headD_cons]
        congr 1
        have e2 : P * (l + p * i + (q + 1) * d) = P * (l + p * i + q * d) + P * d := by
          rw [← Nat.mul_add, Nat.succ_mul]; congr 1; omega
        have e3 : P * (l + (p + 1) * i + q * d) = P * (l + p * i + q * d) + P * i := by
          rw [← Nat.mul_add, Nat.succ_mul]; congr 1; omega
        omega
  | _, (_, _) :: _, (_, _) :: _, (_ :: _) :: _, [], _, hl, _ => by cases hl
  | _, [], [], _ :: _, _, h, _, _ => by cases h
  | _, [], _ :: _, _, _, h, _, _ => by cases h
  | _, _ :: _, [], _, _, h, _, _ => by cases h
  | _, _ :: _, _ :: _, [], _, h, _, _ => by cases h
  | _, _ :: _, _ :: _, [] :: _, _, h, _, _ => by cases h

/-- `j` uses: the variables without what the uses take away (`low`), and after the uses. -/
def move (j : LF) : List (Nat × Nat) → List LF → Option (List LF × List LF)
  | [], [] => some ([], [])
  | (i, d) :: D, X :: Xs =>
    match sub? X (smul d j) with
    | none => none
    | some l =>
      match move j D Xs with
      | none => none
      | some (ls, ms) => some (l :: ls, add l (smul i j) :: ms)
  | _, _ => none

theorem move_ok (x : List Nat) (j : LF) : ∀ (D : List (Nat × Nat)) (Xs ls ms : List LF), move j D Xs = some (ls, ms) →
    ls.length = D.length ∧ Xs.map (ev x) = at_ D (ls.map (ev x)) 0 (ev x j) ∧
      ms.map (ev x) = at_ D (ls.map (ev x)) (ev x j) 0
  | [], [], _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | [], _ :: _, _, _, h => by cases h
  | _ :: _, [], _, _, h => by cases h
  | (i, d) :: D, X :: Xs, ls, ms, h => by
    simp only [move] at h
    cases e : sub? X (smul d j) with
    | none => rw [e] at h; cases h
    | some l =>
      rw [e] at h
      cases e1 : move j D Xs with
      | none => rw [e1] at h; cases h
      | some r =>
        obtain ⟨ls', ms'⟩ := r
        rw [e1] at h; cases h
        obtain ⟨h1, h2, h3⟩ := move_ok x j D Xs ls' ms' e1
        refine ⟨by simp [h1], ?_, ?_⟩
        · simp only [List.map_cons, at_, h2, ev_sub? x e, ev_smul]
          rw [Nat.mul_comm d]; simp
        · simp only [List.map_cons, at_, h3, ev_add, ev_smul]
          rw [Nat.mul_comm i]; simp

/-- A form at most the product of two forms. -/
def mulLe (j f : LF) : LF :=
  match j with
  | [] => []
  | a :: bs => bif isZero bs then smul a f else smul (f.headD 0) (a :: bs)

theorem mulLe_ok (x : List Nat) (j f : LF) : ev x (mulLe j f) ≤ ev x j * ev x f := by
  cases j with
  | nil => simp [mulLe]
  | cons a bs =>
    simp only [mulLe]
    cases e : isZero bs with
    | true => rw [Bool.cond_true, ev_smul, ev_cons, dot_isZero bs x e]; exact Nat.le_refl _
    | false =>
      rw [Bool.cond_false, ev_smul, Nat.mul_comm]
      exact Nat.mul_le_mul_left _ (by cases f <;> simp)

/-- Turn every number of a list of forms into a numeral before going on (for the kernel). -/
def forceF {α : Type} : LF → (LF → α) → α
  | [], k => k []
  | a :: f, k => force a fun a => forceF f fun f => k (a :: f)

def forceL {α : Type} : List LF → (List LF → α) → α
  | [], k => k []
  | f :: l, k => forceF f fun f => forceL l fun l => k (f :: l)

@[simp] theorem forceF_eq {α : Type} : ∀ (f : LF) (k : LF → α), forceF f k = k f
  | [], _ => rfl
  | a :: f, k => by simp only [forceF, force_eq, forceF_eq f]

@[simp] theorem forceL_eq {α : Type} : ∀ (l : List LF) (k : List LF → α), forceL l k = k l
  | [], _ => rfl
  | f :: l, k => by simp only [forceL, forceF_eq, forceL_eq l]

/-- Use a rule at the variables `Xs`: the new counts, and the steps. -/
def Entry.use (e : Entry) (Xs : List LF) : Option LF → Option (List LF × LF)
  | none => some (e.G.map (subst Xs), subst Xs e.st)
  | some j =>
    match e.D with
    | [] => none
    | _ =>
      match move j e.D Xs with
      | none => none
      | some (ls, ms) => forceL ls fun ls => forceL ms fun ms =>
        some (e.G.map (subst ms), add (mulLe j (subst ls e.st)) (subst ms e.st))

section
variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q)) (shp : Tree (Shape Q))

/-- What a rule says. -/
def Good (e : Entry) : Prop :=
  (∀ x Y Z, (e.eL = true → Y = blank) → (e.eR = true → Z = blank) →
      ReachGe δ ((shp.get e.src).cfg Y Z (inst e.F x)) ((shp.get e.dst).cfg Y Z (e.G.map (ev x))) (ev x e.st)) ∧
    (e.D ≠ [] → e.src = e.dst ∧ moves 0 e.F e.D e.G = true)

variable {δ shp}

theorem Good.iterate {e : Entry} (h : Good δ shp e) {Y Z : Tape} (hY : e.eL = true → Y = blank) (hZ : e.eR = true → Z = blank)
    (hD : e.D ≠ []) (low : List Nat) (hl : low.length = e.D.length) :
    ∀ q p, ReachGe δ ((shp.get e.src).cfg Y Z (inst e.F (at_ e.D low p q)))
      ((shp.get e.src).cfg Y Z (inst e.F (at_ e.D low (p + q) 0))) (q * ev low e.st)
  | 0, p => by simpa using ReachGe.refl δ _
  | q + 1, p => by
    obtain ⟨h1, h2⟩ := h
    obtain ⟨h2, h3⟩ := h2 hD
    have a := h1 (at_ e.D low p (q + 1)) Y Z hY hZ
    rw [← h2, moves_ok _ p q 0 e.F e.D e.G low h3 hl rfl] at a
    have b := Good.iterate ⟨h1, fun _ => ⟨h2, h3⟩⟩ hY hZ hD low hl q (p + 1)
    rw [show p + 1 + q = p + (q + 1) by omega] at b
    refine (ReachGe.trans δ a b).mono δ ?_
    have := ev_at p (q + 1) e.D low e.st hl
    rw [Nat.succ_mul]; omega

theorem Good.use {e : Entry} (h : Good δ shp e) {gs Xs hs : List LF} {j : Option LF} {t : LF} (hs1 : solve e.F gs = some Xs)
    (hu : e.use Xs j = some (hs, t)) (x : List Nat)
    {Y Z : Tape} (hY : e.eL = true → Y = blank) (hZ : e.eR = true → Z = blank) :
    ReachGe δ ((shp.get e.src).cfg Y Z (gs.map (ev x))) ((shp.get e.dst).cfg Y Z (hs.map (ev x))) (ev x t) := by
  have key : ∀ Ys : List LF, (e.G.map (subst Ys)).map (ev x) = e.G.map (ev (Ys.map (ev x))) := fun Ys => by
    rw [List.map_map]; exact List.map_congr_left fun f _ => ev_subst x Ys f
  rw [solve_ok x _ _ _ hs1]
  cases j with
  | none =>
    simp only [Entry.use, Option.some.injEq, Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    rw [key, ev_subst]
    exact h.1 _ Y Z hY hZ
  | some j =>
    simp only [Entry.use] at hu
    cases hd : e.D with
    | nil => rw [hd] at hu; cases hu
    | cons d0 D0 =>
      rw [hd] at hu
      simp only [forceL_eq] at hu
      rw [← hd] at hu
      have hD : e.D ≠ [] := by rw [hd]; exact List.cons_ne_nil _ _
      cases hm : move j e.D Xs with
      | none => rw [hm] at hu; cases hu
      | some r =>
        obtain ⟨ls, ms⟩ := r
        rw [hm] at hu
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        obtain ⟨h1, h2, h3⟩ := move_ok x j e.D Xs ls ms hm
        have a := h.iterate hY hZ hD (ls.map (ev x)) (by simpa using h1) (ev x j) 0
        rw [Nat.zero_add, ← h2, ← h3] at a
        have b := h.1 (ms.map (ev x)) Y Z hY hZ
        rw [key, ev_add, ev_subst]
        refine (ReachGe.trans δ a b).mono δ ?_
        have := mulLe_ok x j (subst ls e.st)
        rw [ev_subst] at this
        omega

end

/-! ## The tape of a run -/

/-- A piece of the tape: `n` cells, or a run of them. -/
inductive Tok where
  | bits (n b : Nat)
  | run (n b : Nat) (c : LF)
  deriving DecidableEq, Lean.ToExpr

/-- A side of the tape, nearest first. -/
abbrev Side := List Tok

def tden (x : List Nat) (Z : Tape) : Side → Tape
  | [] => Z
  | .bits n b :: s => app (cells n b) (tden x Z s)
  | .run n b c :: s => rep (ev x c) (cells n b) (tden x Z s)

/-- Take `n` cells spelled by `b`; the cells are stored as numbers, so this is quick for long words. -/
def takeB : Side → Nat → Nat → Option Side
  | .bits m c :: s, n, b =>
    bif Nat.ble n m then
      bif Nat.beq (Nat.mod c (Nat.pow 2 n)) b then
        some (bif Nat.beq n m then s else force (Nat.sub m n) fun m => force (Nat.div c (Nat.pow 2 n)) fun c => .bits m c :: s)
      else none
    else
      bif Nat.beq (Nat.mod b (Nat.pow 2 m)) c then
        force (Nat.sub n m) fun n => force (Nat.div b (Nat.pow 2 m)) fun b => takeB s n b
      else none
  | _, _, _ => none

theorem takeB_ok (x : List Nat) (Z : Tape) : ∀ (s : Side) (n b : Nat) (s' : Side), takeB s n b = some s' →
    tden x Z s = app (cells n b) (tden x Z s')
  | [], _, _, _, h => by cases h
  | .run _ _ _ :: _, _, _, _, h => by cases h
  | .bits m c :: s, n, b, s', h => by
    simp only [takeB, force_eq] at h
    cases e : Nat.ble n m with
    | true =>
      rw [e, Bool.cond_true] at h
      have hle := Nat.le_of_ble_eq_true e
      cases e1 : Nat.beq (Nat.mod c (Nat.pow 2 n)) b with
      | false => rw [e1] at h; cases h
      | true =>
        have hb : c % 2 ^ n = b := Nat.eq_of_beq_eq_true e1
        rw [e1, Bool.cond_true] at h
        have key : cells m c = cells n b ++ cells (m - n) (c / 2 ^ n) := by
          rw [← hb, cells_mod, ← cells_add, Nat.add_sub_cancel' hle]
        cases e2 : Nat.beq n m with
        | true =>
          rw [e2] at h; cases h
          have := Nat.eq_of_beq_eq_true e2
          subst this
          rw [tden, key, Nat.sub_self]; simp [cells]
        | false =>
          rw [e2] at h; cases h
          rw [tden, key, ← app_app]; rfl
    | false =>
      rw [e, Bool.cond_false] at h
      cases e1 : Nat.beq (Nat.mod b (Nat.pow 2 m)) c with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1, Bool.cond_true] at h
        have hc : b % 2 ^ m = c := Nat.eq_of_beq_eq_true e1
        have hle : m ≤ n := by
          rcases Nat.le_total m n with h' | h'
          · exact h'
          · rw [Nat.ble_eq.mpr h'] at e; cases e
        have key : cells n b = cells m c ++ cells (n - m) (b / 2 ^ m) := by
          rw [← hc, cells_mod, ← cells_add, Nat.add_sub_cancel' hle]
        rw [tden, takeB_ok x Z s _ _ s' h, key, ← app_app]; rfl

/-- Take what the shape asks for: the counts, and the tape that is left. -/
def take : List Item → Side → Option (List LF × Side)
  | [], s => some ([], s)
  | (n, b, false) :: p, s =>
    match takeB s n b with
    | none => none
    | some s => take p s
  | (n, b, true) :: p, s =>
    match s with
    | .run n' b' c :: s =>
      bif Nat.beq n' n then
        bif Nat.beq b' b then
          match take p s with
          | none => none
          | some (gs, r) => some (c :: gs, r)
        else none
      else none
    | _ => none

theorem take_ok (x : List Nat) (Z : Tape) : ∀ (p : List Item) (s : Side) (gs : List LF) (s' : Side),
    take p s = some (gs, s') → ∀ cs : List Nat,
      rden (tden x Z s') (fill 1 0 p (gs.map (ev x) ++ cs)).1 = tden x Z s ∧
        (fill 1 0 p (gs.map (ev x) ++ cs)).2 = cs
  | [], s, gs, s', h, cs => by cases h; exact ⟨rfl, rfl⟩
  | (n, b, false) :: p, s, gs, s', h, cs => by
    simp only [take] at h
    cases e : takeB s n b with
    | none => rw [e] at h; cases h
    | some s1 =>
      rw [e] at h
      have := take_ok x Z p s1 gs s' h cs
      refine ⟨?_, this.2⟩
      rw [takeB_ok x Z s n b s1 e, ← this.1]
      simp [fill]
  | (n, b, true) :: p, [], gs, s', h, cs => by cases h
  | (n, b, true) :: p, .bits _ _ :: _, gs, s', h, cs => by cases h
  | (n, b, true) :: p, .run n' b' c :: s, gs, s', h, cs => by
    simp only [take] at h
    cases e : Nat.beq n' n with
    | false => rw [e] at h; cases h
    | true =>
      cases e0 : Nat.beq b' b with
      | false => rw [e, e0] at h; cases h
      | true =>
        rw [e, e0, Bool.cond_true, Bool.cond_true] at h
        cases e1 : take p s with
        | none => rw [e1] at h; cases h
        | some r =>
          obtain ⟨gs1, r⟩ := r
          rw [e1] at h; cases h
          have := take_ok x Z p s gs1 s' e1 cs
          refine ⟨?_, by simpa [fill] using this.2⟩
          rw [tden, ← this.1, Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true e0]
          simp [fill]

/-- Put `n` cells in front. -/
def pushB (n b : Nat) : Side → Side
  | .bits m c :: s =>
    force (Nat.add n m) fun k => force (Nat.add (Nat.mul c (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) fun d => .bits k d :: s
  | s => .bits n b :: s

theorem tden_pushB (x : List Nat) (Z : Tape) (n b : Nat) (s : Side) :
    tden x Z (pushB n b s) = app (cells n b) (tden x Z s) := by
  match s with
  | [] => rfl
  | .run _ _ _ :: _ => rfl
  | .bits m c :: s =>
    simp only [pushB, force_eq, tden]
    have h0 := Nat.two_pow_pos n
    have h1 : (c * 2 ^ n + b % 2 ^ n) % 2 ^ n = b % 2 ^ n := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_mod]
    have h2 : (c * 2 ^ n + b % 2 ^ n) / 2 ^ n = c := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ h0, Nat.div_eq_of_lt (Nat.mod_lt _ h0), Nat.zero_add]
    have key : cells (Nat.add n m) (Nat.add (Nat.mul c (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) = cells n b ++ cells m c := by
      have := cells_add n m (c * 2 ^ n + b % 2 ^ n)
      rw [h2, ← cells_mod n, h1, cells_mod] at this
      exact this
    rw [key, ← app_app]

/-- Is the form a number below `k`? -/
def isSmall (k : Nat) : LF → Bool
  | [] => false
  | c :: bs => bif Nat.blt c k then isZero bs else false

/-- Put a word in front `c` times. -/
def pushN (n b : Nat) (s : Side) : Nat → Side
  | 0 => s
  | c + 1 => pushB n b (pushN n b s c)

theorem tden_pushN (x : List Nat) (Z : Tape) (n b : Nat) (s : Side) : ∀ c : Nat,
    tden x Z (pushN n b s c) = rep c (cells n b) (tden x Z s)
  | 0 => rfl
  | c + 1 => by rw [pushN, tden_pushB, tden_pushN x Z n b s c, rep_succ]

/-- Put a run in front; if its count is a number below `k`, as cells. -/
def pushR (k n b : Nat) (f : LF) (s : Side) : Side :=
  bif isSmall k f then pushN n b s (f.headD 0) else .run n b f :: s

theorem tden_pushR (x : List Nat) (Z : Tape) (k n b : Nat) (f : LF) (s : Side) :
    tden x Z (pushR k n b f s) = rep (ev x f) (cells n b) (tden x Z s) := by
  unfold pushR
  cases e : isSmall k f with
  | false => rfl
  | true =>
    rw [Bool.cond_true, tden_pushN]
    match f, e with
    | c :: bs, e =>
      simp only [isSmall] at e
      cases e1 : Nat.blt c k with
      | false => rw [e1] at e; cases e
      | true => rw [e1] at e; rw [ev_cons, dot_isZero bs x e]; rfl

/-- Put a shape with its counts in front; the counts that are left go to the other side. -/
def put (k : Nat) : List Item → List LF → Side → Side × List LF
  | [], fs, s => (s, fs)
  | (n, b, false) :: p, fs, s => match put k p fs s with | (r, gs) => (pushB n b r, gs)
  | (n, b, true) :: p, f :: fs, s => match put k p fs s with | (r, gs) => (pushR k n b f r, gs)
  | (n, b, true) :: p, [], s => match put k p [] s with | (r, gs) => (.run n b [] :: r, gs)

theorem put_ok (k : Nat) (x : List Nat) (Z : Tape) : ∀ (p : List Item) (fs : List LF) (s : Side),
    rden (tden x Z s) (fill 1 0 p (fs.map (ev x))).1 = tden x Z (put k p fs s).1 ∧
      (fill 1 0 p (fs.map (ev x))).2 = (put k p fs s).2.map (ev x)
  | [], fs, s => ⟨rfl, rfl⟩
  | (n, b, false) :: p, fs, s => by
    have h := put_ok k x Z p fs s
    simp only [fill, put, rden_cons, h.1, h.2, tden_pushB]
    exact ⟨by simp, trivial⟩
  | (n, b, true) :: p, f :: fs, s => by
    have h := put_ok k x Z p fs s
    simp only [List.map_cons, fill, put, rden_cons, h.1, h.2, tden_pushR]
    exact ⟨trivial, trivial⟩
  | (n, b, true) :: p, [], s => by
    have h := put_ok k x Z p [] s
    simp only [List.map_nil] at h
    simp only [List.map_nil, fill, put, rden_cons, h.1, h.2, tden, ev_nil]
    exact ⟨trivial, trivial⟩

/-- If the rule needs blank tape (`e`), the tape is at its end and what is behind is blank (`c`). -/
def atEnd (e c : Bool) (s : Side) : Bool :=
  match e, s with
  | false, _ => true
  | true, [] => c
  | true, _ :: _ => false

theorem atEnd_ok (x : List Nat) {Z : Tape} {e c : Bool} (hZ : c = true → Z = blank) {s : Side} (h : atEnd e c s = true) :
    e = true → tden x Z s = blank := by
  intro he
  subst he
  match s, h with
  | [], h => exact hZ h

/-- A configuration of the run: the shape that gives the state, and the two sides. -/
abbrev Conf := Nat × Side × Side

/-! ## Checking a table -/

section
variable {Q : Type}

/-- A table: the sweeps, the shapes, the rules `0, …, N - 1`, and for each rule the rules to try after it (number `N`: at
the start). -/
structure Tab (Q : Type) where
  sw : List (Sweep Q)
  shp : Tree (Shape Q)
  tbl : Tree Entry
  cand : Tree (List Nat)
  N : Nat
  /-- Runs with a number below this as count are written as cells. -/
  small : Nat

variable [DecidableEq Q] (δ : Q → Bool → Option (Bool × Dir × Q)) (T : Tab Q)

/-- `f ≤ g`, coefficient by coefficient. -/
def leF (f g : LF) : Bool :=
  match sub? g f with
  | some _ => true
  | none => false

theorem leF_ok (x : List Nat) {f g : LF} (h : leF f g = true) : ev x f ≤ ev x g := by
  unfold leF at h
  cases e : sub? g f with
  | none => rw [e] at h; cases h
  | some r => rw [ev_sub? x e]; omega

def eqF (f g : LF) : Bool := leF f g && leF g f

theorem eqF_ok (x : List Nat) {f g : LF} (h : eqF f g = true) : ev x f = ev x g := by
  simp only [eqF, Bool.and_eq_true] at h
  exact Nat.le_antisymm (leF_ok x h.1) (leF_ok x h.2)

/-- The same tape, piece by piece. -/
def eqS : Side → Side → Bool
  | [], [] => true
  | .bits n b :: s, .bits m c :: t => bif Nat.beq n m then (bif Nat.beq b c then eqS s t else false) else false
  | .run n b f :: s, .run m c g :: t =>
    bif Nat.beq n m then (bif Nat.beq b c then (bif eqF f g then eqS s t else false) else false) else false
  | _, _ => false

theorem eqS_ok (x : List Nat) (Z : Tape) : ∀ s t : Side, eqS s t = true → tden x Z s = tden x Z t := by
  intro s t
  fun_induction eqS s t with
  | case1 => intro _; rfl
  | case2 n b s m c t e e1 ih => intro h; rw [tden, tden, ih h, Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true e1]
  | case5 n b f s m c g t e e1 e2 ih =>
    intro h; rw [tden, tden, ih h, Nat.eq_of_beq_eq_true e, Nat.eq_of_beq_eq_true e1, eqF_ok x e2]
  | _ => intro h; cases h

/-- The configuration at `x`, with the tapes `Y` and `Z` behind it. -/
def Tab.cfg (T : Tab Q) (x : List Nat) (Y Z : Tape) (c : Conf) : Cfg Q :=
  ⟨tden x Y c.2.1, tden x Z c.2.2, (T.shp.get c.1).q⟩

/-- A shape with its counts as a configuration. -/
def Tab.conf (s : Nat) (gs : List LF) : Conf :=
  match T.shp.get s with
  | ⟨_, L, R⟩ => match put T.small L gs [] with | (l, hs) => match put T.small R hs [] with | (r, _) => (s, l, r)

/-- Use rule `e`; `u` does it for the counts, and gives the steps. -/
def Tab.useRule (cL cR : Bool) (e : Entry) (u : List LF → Option (List LF × LF)) : Conf → Option (Conf × LF)
  | (s, l, r) =>
    match T.shp.get e.src with
    | ⟨q, L, R⟩ =>
    bif decide ((T.shp.get s).q = q) then
      match take L l with
      | none => none
      | some (g1, l) =>
      match take R r with
      | none => none
      | some (g2, r) =>
      bif atEnd e.eL cL l && atEnd e.eR cR r then
        match u (g1 ++ g2) with
        | none => none
        | some (hs, t) =>
          match T.shp.get e.dst with
          | ⟨_, L, R⟩ => match put T.small L hs l with | (l, hs) => match put T.small R hs r with | (r, _) => some ((e.dst, l, r), t)
      else none
    else none

/-- A rule used for counts that are forms, `j` times and once more. -/
def Entry.forms (e : Entry) (j : Option LF) (gs : List LF) : Option (List LF × LF) :=
  match solve e.F gs with
  | none => none
  | some Xs => forceL Xs fun Xs =>
    match e.use Xs j with
    | none => none
    | some (hs, t) => forceL hs fun hs => some (hs, t)

/-- A chain of rules with numbers below `k`. -/
def runChain (cL cR : Bool) (k : Nat) : List (Nat × Option LF) → Conf → LF → Option (Conf × LF)
  | [], c, t => some (c, t)
  | (i, j) :: l, c, t =>
    bif Nat.blt i k then
      (T.tbl.get i).look fun e =>
        match T.useRule cL cR e (e.forms j) c with
        | none => none
        | some (c, t') => forceF (add t t') fun t => runChain cL cR k l c t
    else none

/-- Is rule `k` right, if the rules before it are? -/
def Tab.checkRule (k : Nat) : Bool :=
  (T.tbl.get k).look fun e =>
    (match e.D with
      | [] => true
      | _ => e.src == e.dst && moves 0 e.F e.D e.G) &&
    match e.how with
    | .base ops =>
      match runOps δ e.eL e.eR T.sw ops ((T.shp.get e.src).fam (vars 0 e.F)) [] with
      | none => false
      | some (c, t) =>
        let c' := (T.shp.get e.dst).fam e.G
        decide (c.q = c'.q) && leF e.st t && same e.eL 100000 c.l c.L [] c'.L && same e.eR 100000 c.r c.R [] c'.R
    | .chain l =>
      match runChain T e.eL e.eR k l (T.conf e.src (vars 0 e.F)) [] with
      | none => false
      | some ((s, l, r), t) =>
        match T.conf e.dst e.G with
        | (s', l', r') => decide ((T.shp.get s).q = (T.shp.get s').q) && leF e.st t && eqS l l' && eqS r r'

/-- The rules `lo, …, lo + n - 1`. -/
def Tab.check (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => bif T.checkRule δ (lo + n) then Tab.check lo n else false

variable {δ T}

omit [DecidableEq Q] in
theorem Tab.conf_ok (x : List Nat) (Y Z : Tape) (s : Nat) (gs : List LF) :
    T.cfg x Y Z (T.conf s gs) = (T.shp.get s).cfg Y Z (gs.map (ev x)) := by
  simp only [Tab.cfg, Tab.conf]
  generalize hS : T.shp.get s = S
  obtain ⟨q, L, R⟩ := S
  have h1 := put_ok T.small x Y L gs []
  have h2 := put_ok T.small x Z R (put T.small L gs []).2 []
  simp only [tden] at h1 h2
  simp only [Shape.cfg, h1.1, h1.2, h2.1]

/-- What `u` must do for rule `e`, at `x`. -/
def Fits (δ : Q → Bool → Option (Bool × Dir × Q)) (T : Tab Q) (e : Entry) (x : List Nat) (u : List LF → Option (List LF × LF)) : Prop :=
  ∀ gs hs t, u gs = some (hs, t) → ∀ Y Z, (e.eL = true → Y = blank) → (e.eR = true → Z = blank) →
    ReachGe δ ((T.shp.get e.src).cfg Y Z (gs.map (ev x))) ((T.shp.get e.dst).cfg Y Z (hs.map (ev x))) (ev x t)

omit [DecidableEq Q] in
theorem Good.forms {e : Entry} (h : Good δ T.shp e) (j : Option LF) (x : List Nat) : Fits δ T e x (e.forms j) := by
  intro gs hs t hu Y Z hY hZ
  simp only [Entry.forms] at hu
  cases e1 : solve e.F gs with
  | none => rw [e1] at hu; cases hu
  | some Xs =>
    rw [e1] at hu
    simp only [forceL_eq] at hu
    cases e2 : e.use Xs j with
    | none => rw [e2] at hu; cases hu
    | some r => obtain ⟨hs1, t1⟩ := r; rw [e2] at hu; cases hu; exact h.use e1 e2 x hY hZ

theorem Tab.useRule_ok {cL cR : Bool} {e : Entry} {u : List LF → Option (List LF × LF)} {x : List Nat} (he : Fits δ T e x u)
    {c c' : Conf} {t : LF} (h : T.useRule cL cR e u c = some (c', t)) {Y Z : Tape} (hY : cL = true → Y = blank)
    (hZ : cR = true → Z = blank) : ReachGe δ (T.cfg x Y Z c) (T.cfg x Y Z c') (ev x t) := by
  obtain ⟨s, l, r⟩ := c
  simp only [Tab.useRule] at h
  generalize hS : T.shp.get e.src = S at h
  obtain ⟨q, L, R⟩ := S
  simp only at h
  cases eq : decide ((T.shp.get s).q = q) with
  | false => rw [eq] at h; cases h
  | true =>
  rw [eq, Bool.cond_true] at h
  cases e1 : take L l with
  | none => rw [e1] at h; cases h
  | some r1 =>
  obtain ⟨g1, l1⟩ := r1
  rw [e1] at h
  simp only at h
  cases e2 : take R r with
  | none => rw [e2] at h; cases h
  | some r2 =>
  obtain ⟨g2, r2⟩ := r2
  rw [e2] at h
  simp only at h
  cases e3 : (atEnd e.eL cL l1 && atEnd e.eR cR r2) with
  | false => rw [e3] at h; cases h
  | true =>
  rw [e3, Bool.cond_true] at h
  rw [Bool.and_eq_true] at e3
  cases e5 : u (g1 ++ g2) with
  | none => rw [e5] at h; cases h
  | some r =>
  obtain ⟨hs, t'⟩ := r
  rw [e5] at h
  generalize hD : T.shp.get e.dst = D at h
  obtain ⟨q', L', R'⟩ := D
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have a := he _ _ _ e5 _ _ (atEnd_ok x hY e3.1) (atEnd_ok x hZ e3.2)
  have t1 := take_ok x Y _ _ _ _ e1 (g2.map (ev x))
  have t2 := take_ok x Z _ _ _ _ e2 []
  rw [List.append_nil] at t2
  have p1 := put_ok T.small x Y L' hs l1
  have p2 := put_ok T.small x Z R' (put T.small L' hs l1).2 r2
  simp only [Shape.cfg, hS, hD, List.map_append, t1.1, t1.2, t2.1, p1.1, p1.2, p2.1] at a
  simp only [Tab.cfg, hD, of_decide_eq_true eq]
  exact a

theorem runChain_ok {cL cR : Bool} (k : Nat) (hk : ∀ i, i < k → Good δ T.shp (T.tbl.get i)) (x : List Nat) {Y Z : Tape}
    (hY : cL = true → Y = blank) (hZ : cR = true → Z = blank) {c0 : Cfg Q} :
    ∀ (l : List (Nat × Option LF)) (c c' : Conf) (t t' : LF), ReachGe δ c0 (T.cfg x Y Z c) (ev x t) →
      runChain T cL cR k l c t = some (c', t') → ReachGe δ c0 (T.cfg x Y Z c') (ev x t')
  | [], c, c', t, t', h0, h => by cases h; exact h0
  | (i, j) :: l, c, c', t, t', h0, h => by
    simp only [runChain] at h
    cases e : Nat.blt i k with
    | false => rw [e] at h; cases h
    | true =>
      rw [e, Bool.cond_true, Entry.look_eq] at h
      cases e1 : T.useRule cL cR (T.tbl.get i) ((T.tbl.get i).forms j) c with
      | none => rw [e1] at h; cases h
      | some r =>
        obtain ⟨c1, t1⟩ := r
        rw [e1] at h
        simp only [forceF_eq] at h
        refine runChain_ok k hk x hY hZ l c1 c' _ t' ?_ h
        rw [ev_add]
        exact ReachGe.trans δ h0 (Tab.useRule_ok ((hk i (blt_lt e)).forms j x) e1 hY hZ)

theorem Tab.checkRule_ok (hw : T.sw.all (Sweep.ok δ) = true) (k : Nat) (hk : ∀ i, i < k → Good δ T.shp (T.tbl.get i))
    (h : T.checkRule δ k = true) : Good δ T.shp (T.tbl.get k) := by
  unfold Tab.checkRule at h
  rw [Entry.look_eq] at h
  generalize T.tbl.get k = e at h ⊢
  simp only [Bool.and_eq_true] at h
  obtain ⟨hD, h⟩ := h
  refine ⟨fun x Y Z hY hZ => ?_, fun hne => ?_⟩
  · cases e1 : e.how with
    | base ops =>
      rw [e1] at h
      simp only at h
      cases e2 : runOps δ e.eL e.eR T.sw ops ((T.shp.get e.src).fam (vars 0 e.F)) [] with
      | none => rw [e2] at h; cases h
      | some r =>
        obtain ⟨c, t⟩ := r
        rw [e2] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        have a := runOps_ok hY hZ (List.all_eq_true.mp hw) x ops _ c [] t rfl e2
        rw [Shape.fam_den, vars_ev, List.drop_zero] at a
        have b : c.den x Y Z = (T.shp.get e.dst).cfg Y Z (e.G.map (ev x)) := by
          rw [← Shape.fam_den]
          simp only [Fam.den, of_decide_eq_true h1, same_ok x hY _ _ _ _ _ h3, same_ok x hZ _ _ _ _ _ h4]
          rfl
        rw [b] at a
        exact ⟨_, leF_ok x h2, a⟩
    | chain l =>
      rw [e1] at h
      simp only at h
      cases e2 : runChain T e.eL e.eR k l (T.conf e.src (vars 0 e.F)) [] with
      | none => rw [e2] at h; cases h
      | some r =>
        obtain ⟨⟨s, l1, r1⟩, t⟩ := r
        rw [e2] at h
        generalize hC : T.conf e.dst e.G = C at h
        obtain ⟨s', l', r'⟩ := C
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h5⟩, h6⟩ := h
        have a := runChain_ok k hk x hY hZ l _ _ [] t (ReachGe.refl δ _) e2
        have b : T.cfg x Y Z (s, l1, r1) = T.cfg x Y Z (T.conf e.dst e.G) := by
          rw [hC]
          simp only [Tab.cfg, of_decide_eq_true h1, eqS_ok x _ _ _ h5, eqS_ok x _ _ _ h6]
        rw [b, Tab.conf_ok, Tab.conf_ok, vars_ev, List.drop_zero] at a
        exact a.mono δ (leF_ok x h2)
  · cases e1 : e.D with
    | nil => exact absurd e1 hne
    | cons d D =>
      rw [e1] at hD
      simp only [Bool.and_eq_true] at hD
      exact ⟨eq_of_beq hD.1, hD.2⟩

theorem Tab.check_ok (lo : Nat) : ∀ n, T.check δ lo n = true → ∀ k, lo ≤ k → k < lo + n → T.checkRule δ k = true
  | 0, _, k, h1, h2 => by omega
  | n + 1, h, k, h1, h2 => by
    simp only [Tab.check] at h
    cases e : T.checkRule δ (lo + n) with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      by_cases hk : k = lo + n
      · rw [hk]; exact e
      · exact Tab.check_ok lo n h k h1 (by omega)

/-- The rules below `n` are good: put together from pieces. -/
def Tab.Upto (δ : Q → Bool → Option (Bool × Dir × Q)) (T : Tab Q) (n : Nat) : Prop := ∀ k, k < n → Good δ T.shp (T.tbl.get k)

omit [DecidableEq Q] in
theorem Tab.upto_zero : T.Upto δ 0 := fun k h => by omega

theorem Tab.Upto.next {lo n hi : Nat} (h0 : T.Upto δ lo) (hw : T.sw.all (Sweep.ok δ) = true) (h : T.check δ lo n = true)
    (hh : (lo + n == hi) = true) : T.Upto δ hi := by
  rw [← eq_of_beq hh]
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro hk
    by_cases h1 : k < lo
    · exact h0 k h1
    · exact T.checkRule_ok hw k (fun i hi => ih i hi (by omega)) (Tab.check_ok lo n h k (by omega) hk)

/-! ## The run -/

/-- The value of a form, with the kernel's own operations. -/
def val (xs : List Nat) : List Nat → Nat → Nat
  | [], a => a
  | b :: bs, a =>
    match xs with
    | [] => a
    | x :: xs => bif Nat.beq b 0 then val xs bs a else val xs bs (Nat.add a (Nat.mul b x))

theorem val_eq : ∀ (bs xs : List Nat) (a : Nat), val xs bs a = a + dot bs xs
  | [], xs, a => by simp [val]
  | b :: bs, [], a => by simp [val]
  | b :: bs, x :: xs, a => by
    simp only [val, dot_cons]
    cases e : Nat.beq b 0 with
    | true => rw [Bool.cond_true, val_eq bs xs, Nat.eq_of_beq_eq_true e]; omega
    | false =>
      have : Nat.add a (Nat.mul b x) = a + b * x := rfl
      rw [Bool.cond_false, val_eq bs xs, this]; omega

/-- The variables that give the counts, all numbers. -/
def solveN {α : Type} : List (Nat × Nat) → List LF → (List Nat → Option α) → Option α
  | (a, P) :: F, (c :: _) :: gs, k =>
    bif Nat.beq P 0 then (bif Nat.beq c a then solveN F gs fun xs => k (0 :: xs) else none) else
    bif Nat.ble a c then
      force (Nat.sub c a) fun c =>
      bif Nat.beq (Nat.mod c P) 0 then force (Nat.div c P) fun x => solveN F gs fun xs => k (x :: xs) else none
    else none
  | [], [], k => k []
  | _, _, _ => none

theorem solveN_ok {α : Type} {r : α} : ∀ (F : List (Nat × Nat)) (gs : List LF) (k : List Nat → Option α),
    solveN F gs k = some r → ∃ xs, k xs = some r ∧ gs.map (ev []) = inst F xs
  | [], [], k, h => ⟨[], h, rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | _ :: _, [] :: _, _, h => by cases h
  | (a, P) :: F, (c :: bs) :: gs, k, h => by
    simp only [solveN, force_eq] at h
    cases e : Nat.beq P 0 with
    | true =>
      rw [e] at h
      cases e1 : Nat.beq c a with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1] at h
        obtain ⟨xs, h1, h2⟩ := solveN_ok F gs _ h
        refine ⟨0 :: xs, h1, ?_⟩
        simp only [List.map_cons, inst, h2, ev_cons, dot_nil', List.headD_cons, List.tail_cons, Nat.eq_of_beq_eq_true e1, Nat.mul_zero]
    | false =>
      rw [e] at h
      cases e1 : Nat.ble a c with
      | false => rw [e1] at h; cases h
      | true =>
        rw [e1] at h
        cases e2 : Nat.beq (Nat.mod (Nat.sub c a) P) 0 with
        | false => rw [e2] at h; cases h
        | true =>
          rw [e2] at h
          obtain ⟨xs, h1, h2⟩ := solveN_ok F gs _ h
          refine ⟨_, h1, ?_⟩
          have h3 := Nat.le_of_ble_eq_true e1
          have h4 : P * Nat.div (Nat.sub c a) P = c - a :=
            Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true e2))
          simp only [List.map_cons, inst, h2, ev_cons, dot_nil', List.headD_cons, List.tail_cons, h4]
          congr 1; omega

/-- How often the variables allow the uses of a rule, before the last. -/
def times : List (Nat × Nat) → List Nat → Option Nat → Option Nat
  | (_, d) :: D, x :: xs, m =>
    bif Nat.beq d 0 then times D xs m else
    force (Nat.div x d) fun j =>
    match m with
    | none => times D xs (some j)
    | some m => times D xs (some (bif Nat.ble m j then m else j))
  | _, _, m => m

/-- `j` uses: the variables without what the uses take away, and after the uses. -/
def moveN {α : Type} (j : Nat) : List (Nat × Nat) → List Nat → (List Nat → List Nat → Option α) → Option α
  | (i, d) :: D, x :: xs, k =>
    force (Nat.mul d j) fun y =>
    bif Nat.ble y x then
      force (Nat.sub x y) fun l => force (Nat.add l (Nat.mul i j)) fun m => moveN j D xs fun ls ms => k (l :: ls) (m :: ms)
    else none
  | [], [], k => k [] []
  | _, _, _ => none

theorem moveN_ok {α : Type} {r : α} (j : Nat) : ∀ (D : List (Nat × Nat)) (xs : List Nat) (k : List Nat → List Nat → Option α),
    moveN j D xs k = some r → ∃ ls, k ls (at_ D ls j 0) = some r ∧ ls.length = D.length ∧ xs = at_ D ls 0 j
  | [], [], k, h => ⟨[], h, rfl, rfl⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | (i, d) :: D, x :: xs, k, h => by
    simp only [moveN, force_eq] at h
    cases e : Nat.ble (Nat.mul d j) x with
    | false => rw [e] at h; cases h
    | true =>
      rw [e] at h
      obtain ⟨ls, h1, h2, h3⟩ := moveN_ok j D xs _ h
      have h4 : d * j ≤ x := Nat.le_of_ble_eq_true e
      have h5 : Nat.sub x (Nat.mul d j) = x - d * j := rfl
      have h6 : Nat.add (Nat.sub x (Nat.mul d j)) (Nat.mul i j) = x - d * j + j * i + 0 * d := by
        rw [Nat.mul_comm j i, Nat.zero_mul]; rfl
      refine ⟨(x - d * j) :: ls, ?_, by simp [h2], ?_⟩
      · simp only [at_]; rw [← h6]; exact h1
      · simp only [at_, ← h3]; congr 1; rw [Nat.mul_comm j d]; omega

/-- The new counts. -/
def counts {α : Type} (xs : List Nat) : List LF → (List LF → α) → α
  | [], k => k []
  | [] :: G, k => counts xs G fun hs => k ([0] :: hs)
  | (a :: bs) :: G, k => force (val xs bs a) fun c => counts xs G fun hs => k ([c] :: hs)

theorem counts_eq {α : Type} (xs : List Nat) : ∀ (G : List LF) (k : List LF → α),
    counts xs G k = k (G.map fun f => [ev xs f])
  | [], _ => rfl
  | [] :: G, k => by simp only [counts, counts_eq xs G, List.map_cons, ev_nil]
  | (a :: bs) :: G, k => by simp only [counts, counts_eq xs G, List.map_cons, force_eq, val_eq, ev_cons]

/-- A rule used for counts that are numbers, as often as it can be. -/
def Entry.nums (e : Entry) (gs : List LF) : Option (List LF × LF) :=
  solveN e.F gs fun xs =>
    match times e.D xs none with
    | none => counts xs e.G fun hs => some (hs, [val xs e.st.tail (e.st.headD 0)])
    | some j =>
      match e.D with
      | [] => none
      | _ => moveN j e.D xs fun ls ms => counts ms e.G fun hs =>
        some (hs, [Nat.add (Nat.mul j (val ls e.st.tail (e.st.headD 0))) (val ms e.st.tail (e.st.headD 0))])

theorem ev_split (xs : List Nat) (f : LF) : val xs f.tail (f.headD 0) = ev xs f := by
  cases f <;> simp [val_eq]

omit [DecidableEq Q] in
theorem Good.nums {e : Entry} (h : Good δ T.shp e) : Fits δ T e [] e.nums := by
  intro gs hs t hu Y Z hY hZ
  obtain ⟨xs, h1, h2⟩ := solveN_ok _ _ _ hu
  have key : ∀ ys, (e.G.map fun f => [ev ys f]).map (ev []) = e.G.map (ev ys) := fun ys => by
    rw [List.map_map]; exact List.map_congr_left fun f _ => by simp
  rw [h2]
  cases e1 : times e.D xs none with
  | none =>
    rw [e1] at h1
    simp only [counts_eq, ev_split, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    rw [key]
    simpa using h.1 xs Y Z hY hZ
  | some j =>
    rw [e1] at h1
    simp only at h1
    cases hd : e.D with
    | nil => rw [hd] at h1; cases h1
    | cons d0 D0 =>
      rw [hd] at h1
      simp only at h1
      rw [← hd] at h1
      have hD : e.D ≠ [] := by rw [hd]; exact List.cons_ne_nil _ _
      obtain ⟨ls, h3, h4, rfl⟩ := moveN_ok _ _ _ _ h1
      simp only [counts_eq, ev_split, Option.some.injEq, Prod.mk.injEq] at h3
      obtain ⟨rfl, rfl⟩ := h3
      have a := h.iterate hY hZ hD ls h4 j 0
      rw [Nat.zero_add] at a
      rw [key]
      refine (ReachGe.trans δ a (h.1 _ Y Z hY hZ)).mono δ ?_
      have : ev [] [Nat.add (Nat.mul j (ev ls e.st)) (ev (at_ e.D ls j 0) e.st)] = j * ev ls e.st + ev (at_ e.D ls j 0) e.st := by
        simp only [ev_cons, dot_nil]; rfl
      rw [this]
      exact Nat.le_refl _

/-- The state of the run: the last rule, the configuration and the steps so far (at least). -/
abbrev St := Nat × Conf × LF

instance : DecidableEq Conf := inferInstance

instance : DecidableEq St := inferInstance

variable (T)

/-- Use the first rule of the list that fits, as often as it can be used. -/
def tryRules (c : Conf) (t : LF) : List Nat → Option St
  | [] => none
  | i :: l =>
    bif Nat.blt i T.N then
      (T.tbl.get i).look fun e =>
        match T.useRule true true e e.nums c with
        | none => tryRules c t l
        | some (c, t') => forceF (add t t') fun t => some (i, c, t)
    else none

/-- One rule used, as often as it can be. -/
def Tab.next : St → Option St
  | (p, c, t) => tryRules T c t (T.cand.get p)

/-- `2^j` uses of rules. -/
def Tab.stage (j : Nat) (s : St) : Option St := dbl T.next j s

/-- The start. -/
def Tab.start : St := (T.N, (0, [], []), [])

variable {T}

/-- The state is reached from the blank tape. -/
def Tab.Reached (δ : Q → Bool → Option (Bool × Dir × Q)) (T : Tab Q) (q0 : Q) (s : St) : Prop :=
  ReachGe δ (blankCfg q0) (T.cfg [] blank blank s.2.1) (ev [] s.2.2)

theorem tryRules_ok (hT : T.Upto δ T.N) {q0 : Q} (p : Nat) (c : Conf) (t : LF) (h0 : T.Reached δ q0 (p, c, t)) :
    ∀ (l : List Nat) (s' : St), tryRules T c t l = some s' → T.Reached δ q0 s'
  | [], _, h => by cases h
  | i :: l, s', h => by
    simp only [tryRules] at h
    cases e : Nat.blt i T.N with
    | false => rw [e] at h; cases h
    | true =>
      rw [e, Bool.cond_true, Entry.look_eq] at h
      cases e1 : T.useRule true true (T.tbl.get i) (T.tbl.get i).nums c with
      | none => rw [e1] at h; exact tryRules_ok hT p c t h0 l s' h
      | some r =>
        obtain ⟨c1, t1⟩ := r
        rw [e1] at h
        simp only [forceF_eq, Option.some.injEq] at h
        subst h
        unfold Tab.Reached
        rw [ev_add]
        exact ReachGe.trans δ h0 (Tab.useRule_ok (hT i (blt_lt e)).nums e1 (fun _ => rfl) (fun _ => rfl))

theorem dbl_reached (hT : T.Upto δ T.N) {q0 : Q} : ∀ (j : Nat) (s s' : St), T.Reached δ q0 s →
    dbl T.next j s = some s' → T.Reached δ q0 s'
  | 0, s, s', h0, h => tryRules_ok hT s.1 s.2.1 s.2.2 h0 _ s' h
  | j + 1, s, s', h0, h => by
    unfold dbl at h
    split at h
    · cases h
    · rename_i r hr
      exact dbl_reached hT j r s' (dbl_reached hT j s r h0 hr) h

/-- A stage of the run. -/
theorem Tab.Reached.stage {q0 : Q} {s s' : St} (h0 : T.Reached δ q0 s) (hT : T.Upto δ T.N) (j : Nat)
    (h : T.stage j s = some s') : T.Reached δ q0 s' := dbl_reached hT j s s' h0 h

theorem Tab.reached_start {q0 : Q} (h : decide ((T.shp.get 0).q = q0) = true) : T.Reached δ q0 T.start := by
  cases of_decide_eq_true h
  exact ReachGe.refl δ _

omit [DecidableEq Q] in
/-- **Long run.** If the run of a good table counts `N` steps, the machine makes `N` steps from the blank tape without
halting. -/
theorem Tab.Reached.runs {q0 : Q} {s : St} (h : T.Reached δ q0 s) (N : Nat) (hN : Nat.ble N (s.2.2.headD 0) = true) :
    ∃ c, steps δ N (blankCfg q0) = some c := by
  refine ReachGe.runs δ (h.mono δ ?_)
  have := Nat.le_of_ble_eq_true hN
  cases hs : s.2.2 with
  | nil => rw [hs] at this; simpa using this
  | cons b bs => rw [hs] at this; simpa using this

end
end RT
end TM

import Pieces

/-!
# The carry rule of 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---, for every digit list

The tape at a *K-configuration* (state B on the blank cell right of the visited tape) reads, left to right,

    J  digit_{n-1} ... digit_1 digit_0  (10)^a 0 0 0 (10)^b  B>

A digit is `(10)^u 0 (10)^w 1` (a digit 1, `Dg.one u w`) or `(10)^u 0 0 0 (10)^w 1` (a digit 0, `Dg.zero u w`);
in busycoq's `Sk1Class2_v2.v` these are `d1 u (w+1)` and `d0 u (w+1)`.  The digits are a binary counter, the least
significant one next to the block `(10)^a`.

`carry` proves one sweep for every list of digits: the leading digits 1 (each with at least two `10`s in its first
block and at least one in its second) become digits 0, each losing one `10` from its second block; the first digit 0
(with at least one `10` in its second block) becomes a 1, one `10` moving from its second block to its first; a and
b grow by one and two.  It takes exactly 32 + 8a + 8b + (8u + 4w + 4 for each passed digit) + 4w + 4 steps
(a, b, u, w as on the tape before the sweep).

This is busycoq's `M_spec` of `Sk1Class2_v2.v` (for the machine 1RB0LE_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---, which
differs from this one only in A1), with one more hypothesis: every passed digit has at least two `10`s in its first
block.  With only one, this machine's A1 = 0LC (instead of 0LE) turns the carry back: such a digit is a *wall*.

The same table runs the holdout 1RB0RE_1LC0RD_1LD0LD_1RA0LC_1RA1RF_1RA--- (from state D, mirrored), so the rule
holds there too.
-/

namespace H83065

open TM

/-- A digit of the counter. -/
inductive Dg where
  /-- `(10)^u 0 (10)^w 1` -/
  | one (u w : Nat)
  /-- `(10)^u 0 0 0 (10)^w 1` -/
  | zero (u w : Nat)

/-- A digit without its last cell (which is a 1), in front of `X`, nearest cell first. -/
def dp : Dg → Tape → Tape
  | .one u w, X => rep w [false, true] (cons false (rep u [false, true] X))
  | .zero u w, X => rep w [false, true] (cons false (cons false (cons false (rep u [false, true] X))))

/-- A list of digits, least significant first, in front of the left end `J`. -/
def digs : List Dg → Tape → Tape
  | [], J => J
  | d :: t, J => cons true (dp d (digs t J))

/-- The K-configuration with digits `ds`, blocks `a` and `b`, and left end `J`. -/
def K (ds : List Dg) (a b : Nat) (J : Tape) : Config :=
  ⟨rep b [false, true] (cons false (cons false (cons false (rep a [false, true] (digs ds J))))), blank, .B⟩

/-- Passed digits before the sweep: `(u, w)` stands for the digit 1 `one (u + 2) (w + 1)`. -/
def ones (os : List (Nat × Nat)) : List Dg := os.map fun o => Dg.one (o.1 + 2) (o.2 + 1)

/-- The same digits after the sweep: digits 0, `zero (u + 2) w`. -/
def zeros (os : List (Nat × Nat)) : List Dg := os.map fun o => Dg.zero (o.1 + 2) o.2

/-- Steps spent on the passed digits, there and back. -/
def passCost (os : List (Nat × Nat)) : Nat := (os.map fun o => 8 * (o.1 + 2) + 4 * (o.2 + 1) + 4).sum

/-! ## Re-bracketing -/

theorem rot (x y : Bool) (n : Nat) (X : Tape) : cons x (rep n [y, x] (cons y X)) = rep (n + 1) [x, y] X := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    show cons x (cons y (cons x (rep n [y, x] (cons y X)))) = cons x (cons y (rep (n + 1) [x, y] X))
    rw [ih]

theorem rot' (x y : Bool) (n : Nat) (X : Tape) : rep n [x, y] (cons x X) = cons x (rep n [y, x] X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    show cons x (cons y (rep n [x, y] (cons x X))) = cons x (cons y (cons x (rep n [y, x] X)))
    rw [ih]

theorem digs_append (xs ys : List Dg) (J : Tape) : digs (xs ++ ys) J = digs xs (digs ys J) := by
  induction xs with
  | nil => rfl
  | cons d t ih => simp [digs, ih]

/-! ## The left pass over the digits 1 -/

/-- E on the last cell of the first digit of `d :: t`, with `R` to its right. -/
def P (d : Dg) (t : List Dg) (J R : Tape) : Config := ⟨dp d (digs t J), cons true R, .E⟩

/-- What the left pass leaves to the right of the head for one passed digit. -/
def lout (o : Nat × Nat) (R : Tape) : Tape :=
  cons false (rep o.1 [true, false] (cons true (cons false (cons true (cons true (cons false
    (rep o.2 [true, false] (cons true (cons true R)))))))))

def lfold : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | o :: os, R => lfold os (lout o R)

def lcost (os : List (Nat × Nat)) : Nat := (os.map fun o => 2 * o.1 + 2 * o.2 + 8).sum

theorem left_pass (os : List (Nat × Nat)) (s : Dg) (rest : List Dg) (J : Tape) :
    ∀ R : Tape, ∀ d : Dg, ∀ t : List Dg, d :: t = ones os ++ s :: rest →
      steps (lcost os) (P d t J R) = some (P s rest J (lfold os R)) := by
  induction os with
  | nil =>
    intro R d t h
    simp [ones] at h
    obtain ⟨rfl, rfl⟩ := h
    rfl
  | cons o os ih =>
    intro R d t h
    obtain ⟨u, v⟩ := o
    simp [ones] at h
    obtain ⟨rfl, rfl⟩ := h
    -- the next digit exists: it is the first of `ones os ++ s :: rest`
    cases hn : ones os ++ s :: rest with
    | nil => simp at hn
    | cons d' t' =>
      have h1 : steps (2 * u + 2 * v + 8) (P (Dg.one (u + 2) (v + 1)) (d' :: t') J R)
          = some (P d' t' J (lout (u, v) R)) := lpass u v (dp d' (digs t' J)) R
      have h2 := ih (lout (u, v) R) d' t' hn.symm
      have e : lcost ((u, v) :: os) = (2 * u + 2 * v + 8) + lcost os := by simp [lcost]
      rw [e]
      have e2 : List.map (fun o => Dg.one (o.1 + 2) (o.2 + 1)) os ++ s :: rest = d' :: t' := by
        simpa [ones] using hn
      rw [e2]
      exact steps_seq trans h1 h2

/-! ## The way back -/

theorem lout_eq (u v : Nat) (R : Tape) :
    lout (u, v) R = rep (u + 2) [false, true] (rep (v + 1) [true, false] (cons true (cons true R))) := by
  simp only [lout]
  rw [rot false true u]
  exact rep_app_comm (u + 1) [false, true] (rep (v + 1) [true, false] (cons true (cons true R)))

def rcost (os : List (Nat × Nat)) : Nat := (os.map fun o => 6 * (o.1 + 2) + 2 * (o.2 + 1) + 2).sum

theorem right_pass (os : List (Nat × Nat)) :
    ∀ X R : Tape, steps (rcost os) ⟨X, cons true (cons true (lfold os R)), .C⟩
      = some ⟨digs (zeros os) X, cons true (cons true R), .C⟩ := by
  induction os with
  | nil => intro X R; rfl
  | cons o os ih =>
    intro X R
    obtain ⟨u, v⟩ := o
    have h1 := ih X (lout (u, v) R)
    have h2 := rpass (u + 2) (v + 1) (digs (zeros os) X) R
    rw [← lout_eq] at h2
    have e : rcost ((u, v) :: os) = rcost os + (6 * (u + 2) + 2 * (v + 1) + 2) := by
      simp [rcost]; omega
    rw [e]
    refine (steps_seq trans h1 h2).trans ?_
    congr 2
    show rep (v + 1) [true, false] (cons false (cons false (rep (u + 2) [false, true] (digs (zeros os) X))))
      = cons true (rep v [false, true] (cons false (cons false (cons false (rep (u + 2) [false, true]
          (digs (zeros os) X))))))
    rw [← rot true false v]

/-! ## One sweep -/

/-- What `chunkA` leaves right of the head. -/
def RA (a b : Nat) : Tape :=
  cons false (rep a [true, false] (cons true (cons false (cons true (cons true (cons false (cons true
    (rep (b + 1) [false, true] (cons false (cons true blank))))))))))

theorem RA_eq (a b : Nat) :
    RA a b = rep (a + 1) [false, true] (cons false (cons true (cons true (rep (b + 3) [false, true] blank)))) := by
  simp only [RA]
  rw [rot false true a]
  have e : rep (b + 1) [false, true] (cons false (cons true blank)) = rep (b + 2) [false, true] blank :=
    rep_app_comm (b + 1) [false, true] blank
  rw [e]
  rfl

theorem zeros_append (os : List (Nat × Nat)) (ds : List Dg) (J : Tape) :
    digs (zeros os ++ ds) J = digs (zeros os) (digs ds J) := digs_append _ _ _

theorem passCost_eq (os : List (Nat × Nat)) : passCost os = lcost os + rcost os := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    simp only [passCost, lcost, rcost, List.map_cons, List.sum_cons] at ih ⊢
    omega

/-- One sweep of the counter for every digit list: the carry passes the digits 1 of `os` and stops at the digit 0
`zero u (w + 1)`; `rest` and the left end `J` are not looked at. -/
theorem carry (os : List (Nat × Nat)) (u w : Nat) (rest : List Dg) (a b : Nat) (J : Tape) :
    steps (32 + 8 * (a + 1) + 8 * (b + 1) + passCost os + 4 * (w + 1) + 4)
        (K (ones os ++ Dg.zero u (w + 1) :: rest) (a + 1) (b + 1) J)
      = some (K (zeros os ++ Dg.one (u + 1) w :: rest) (a + 2) (b + 3) J) := by
  cases hd : ones os ++ Dg.zero u (w + 1) :: rest with
  | nil => simp at hd
  | cons d t =>
    -- 1. from the right end back to the last cell of the first digit
    have h1 : steps (2 * a + 6 * b + 26) (K (d :: t) (a + 1) (b + 1) J) = some (P d t J (RA a b)) :=
      chunkA a b (dp d (digs t J))
    -- 2. over the digits 1
    have h2 := left_pass os (Dg.zero u (w + 1)) rest J (RA a b) d t hd.symm
    -- 3. the digit 0 becomes a 1
    have h3 : steps (4 * w + 9) (P (Dg.zero u (w + 1)) rest J (lfold os (RA a b)))
        = some ⟨digs (Dg.one (u + 1) w :: rest) J, cons true (cons true (lfold os (RA a b))), .C⟩ := by
      have h := lstop u w (digs rest J) (lfold os (RA a b))
      rw [rot' true false w] at h
      exact h
    -- 4. back over the passed digits, which become digits 0
    have h4 := right_pass os (digs (Dg.one (u + 1) w :: rest) J) (RA a b)
    -- 5. to the right end
    have h5 : steps (6 * (a + 1) + 2 * (b + 1) + 13)
        ⟨digs (zeros os) (digs (Dg.one (u + 1) w :: rest) J), cons true (cons true (RA a b)), .C⟩
        = some (K (zeros os ++ Dg.one (u + 1) w :: rest) (a + 2) (b + 3) J) := by
      rw [RA_eq]
      simp only [K]
      rw [zeros_append]
      exact chunkC (a + 1) (b + 1) _
    have h := steps_seq trans (steps_seq trans (steps_seq trans (steps_seq trans h1 h2) h3) h4) h5
    refine steps_congr trans ?_ h
    have e1 := passCost_eq os
    omega

end H83065

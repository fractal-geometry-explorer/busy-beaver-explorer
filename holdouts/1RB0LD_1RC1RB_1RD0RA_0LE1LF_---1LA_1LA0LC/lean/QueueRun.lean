import Middle

/-!
# The machine as a program: two ends made of cells, and a queue of numbers between them

The program keeps the cells near the two ends of the tape and the quiet middle (`Middle.lean`) as a queue of numbers.  Near the ends it works
cell by cell (`loc`); the middle is crossed in one move, there and back, with the number of steps taken from a sum that the queue carries
along.  Pieces enter the queue at its right end (`grow`) and leave it at its left end (`popF`).

`check_spec`: if `check goal fuel` says so, the machine makes `goal` steps from blank tape without a halt.
-/

namespace H21414

open TM

/-! ## The program -/

/-- What became of a run on a finite stretch of cells: the head left it to the right or to the left, or the fuel ended, or the machine halted. -/
inductive Out where
  | right (q : St) (A : List Bool)
  | left (q : St) (X : List Bool)
  | more (q : St) (A X : List Bool)
  | halt

@[inline] def goLeft (q : St) (w : Bool) (A X : List Bool) : Out :=
  match A with
  | [] => .left q (w :: X)
  | a :: A => .more q A (a :: w :: X)

/-- one step; `A` the cells on the left of the head, nearest first, `X` the cells from the head on -/
@[inline] def st1 (q : St) (A X : List Bool) : Out :=
  match X with
  | [] => .right q A
  | b :: X =>
    match q, b with
    | .A, false => .more .B (true :: A) X
    | .A, true => goLeft .D false A X
    | .B, false => .more .C (true :: A) X
    | .B, true => .more .B (true :: A) X
    | .C, false => .more .D (true :: A) X
    | .C, true => .more .A (false :: A) X
    | .D, false => goLeft .E false A X
    | .D, true => goLeft .F true A X
    | .E, false => .halt
    | .E, true => goLeft .A true A X
    | .F, false => goLeft .A true A X
    | .F, true => goLeft .C false A X

/-- many steps, with the two sweeps four cells at a time -/
def loc : Nat → St → List Bool → List Bool → Out
  | 0, q, A, X => .more q A X
  | f + 1, .B, A, true :: false :: true :: false :: X => loc f .B (true :: false :: true :: true :: A) X
  | f + 1, .D, true :: false :: true :: true :: A, true :: X => loc f .D A (true :: false :: true :: false :: true :: X)
  | f + 1, q, A, X =>
    match st1 q A X with
    | .more q A X => loc f q A X
    | o => o

/-- the pieces of the middle, the first ones in `fr`, the others in `bk` from the end; their number and their sum -/
structure Q where
  fr : List Nat
  bk : List Nat
  n : Nat
  s : Nat

def popF (m : Q) : Option (Nat × Q) :=
  match m.fr with
  | u :: fr => some (u, { m with fr := fr, n := m.n - 1, s := m.s - u })
  | [] =>
    let k := m.bk.length / 2
    match (m.bk.drop k).reverse with
    | u :: fr => some (u, ⟨fr, m.bk.take k, m.n - 1, m.s - u⟩)
    | [] => none

def popB (m : Q) : Option (Nat × Q) :=
  match m.bk with
  | u :: bk => some (u, { m with bk := bk, n := m.n - 1, s := m.s - u })
  | [] =>
    let k := m.fr.length / 2
    match (m.fr.drop k).reverse with
    | u :: bk => some (u, ⟨m.fr.take k, bk, m.n - 1, m.s - u⟩)
    | [] => none

def pushB (m : Q) (u : Nat) : Q := { m with bk := u :: m.bk, n := m.n + 1, s := m.s + u }

/-- `(01010101)^u` in front of a list -/
def l8 : Nat → List Bool → List Bool
  | 0, R => R
  | u + 1, R => false :: true :: false :: true :: false :: true :: false :: true :: l8 u R

/-- a piece in front of a list -/
def lpc (u : Nat) (R : List Bool) : List Bool := false :: true :: false :: true :: true :: false :: true :: l8 u R
def lp6 (R : List Bool) : List Bool := false :: true :: false :: true :: true :: false :: R

def cnt : List Bool → Nat → Nat × List Bool
  | false :: true :: false :: true :: false :: true :: false :: true :: R, u => cnt R (u + 1)
  | R, u => (u, R)

/-- move pieces from the right end into the queue, but leave some cells there -/
def grow : Nat → Q → List Bool → Q × List Bool
  | 0, m, R => (m, R)
  | f + 1, m, R =>
    match R with
    | false :: true :: false :: true :: true :: false :: true :: R1 =>
      match cnt R1 0 with
      | (u, R2) =>
        match R2 with
        | false :: true :: false :: true :: true :: _ => if (R2.drop 40).isEmpty then (m, R) else grow f (pushB m u) R2
        | _ => (m, R)
    | _ => (m, R)

/-- a charged piece, read away from the head -/
def lc8 : Nat → List Bool
  | 0 => [true, true, false, true, true, true, false]
  | u + 1 => true :: true :: false :: true :: true :: true :: false :: true :: lc8 u

def zeros : List Bool := List.replicate 32 false

/-- at the right end, until the head crosses the middle back to the left -/
def goR : Nat → St → List Bool → Q → List Bool → Option (St × Q × List Bool)
  | 0, _, _, _, _ => none
  | f + 1, q, Y, m, Z =>
    match loc 1000000 q Y Z with
    | .left q Z =>
      if m.n = 0 ∨ q = .A then some (q, m, Z) else
      match popB m with
      | some (u, m) =>
        match lc8 u with
        | b :: Y => goR f q Y m (b :: Z)
        | [] => none
      | none => none
    | .right q Y => goR f q Y m zeros
    | .more q Y Z => goR f q Y m Z
    | .halt => none

/-- the head and the two ends, with the middle between `X` and `R` -/
structure Two where
  q : St
  A : List Bool
  X : List Bool
  m : Q
  R : List Bool

/-- just back from the right, the row six cells further left: go on until these six cells can be moved to the other end -/
def goC : Nat → St → List Bool → List Bool → Q → List Bool → Option Two
  | 0, _, _, _, _, _ => none
  | f + 1, q, A, X, m, R =>
    match X with
    | [a, b, false, true, false, true, true, false] => some ⟨q, A, [a, b], m, lp6 R⟩
    | _ =>
      match st1 q A X with
      | .more q A X => goC f q A X m R
      | .left q X => goC f q zeros (false :: X) m R
      | .right q A =>
        if m.n = 0 then some ⟨q, A, [], m, R⟩ else
        match popF m with
        | some (u, m) => some ⟨q, A, true :: l8 u [], m, lp6 R⟩
        | none => none
      | .halt => none

/-- the end of a trip: state, left end, middle, right end, and a lower bound for the steps through the middle -/
structure End where
  q : St
  A : List Bool
  m : Q
  R : List Bool
  c : Nat

def cR (m : Q) : Nat := 8 * m.s + 37 * m.n
def cL (m : Q) : Nat := 12 * m.s + 9 * m.n

/-- at the left end, until the head crosses the middle -/
def goL : Nat → St → List Bool → List Bool → Q → List Bool → Option End
  | 0, _, _, _, _, _ => none
  | f + 1, q, A, X, m, R =>
    match loc 1000000 q A X with
    | .more q A X => goL f q A X m R
    | .left q X => goL f q zeros (false :: X) m R
    | .right q A =>
      if m.n = 0 then some ⟨q, A, m, R, 0⟩ else
      if q = .B then
        if m.n % 2 = 0 then some ⟨q, A, m, R, cR m⟩ else
        match popB m with
        | some (u, m) => some ⟨q, A, m, lpc u R, cR m⟩
        | none => none
      else
        match popF m with
        | some (u, m) => goL f q A (lpc u []) m R
        | none => none
    | .halt => none

/-- from one arrival at the right end to the next -/
def trip (q : St) (A : List Bool) (m : Q) (Z : List Bool) : Option End :=
  match goR 1000000000 q [] m Z with
  | none => none
  | some (q, m, Z) =>
    match (match A with
      | [] => goC 1000000000 q [] [false] m Z
      | a :: A => goC 1000000000 q A [a] m Z) with
    | none => none
    | some ⟨q, A, X, m', R⟩ =>
      match grow 1000000000 m' R with
      | (m', R) =>
        match goL 1000000000 q A X m' R with
        | some e => some { e with c := e.c + cL m }
        | none => none

def trips (goal : Nat) : Nat → St → List Bool → Q → List Bool → Nat → Bool
  | 0, _, _, _, _, _ => false
  | f + 1, q, A, m, R, t =>
    if goal ≤ t then true else
    match trip q A m R with
    | some ⟨q, A, m, R, c⟩ => trips goal f q A m R (t + c)
    | none => false

def check (goal fuel : Nat) : Bool := trips goal fuel .A [] ⟨[], [], 0, 0⟩ [] 0

end H21414

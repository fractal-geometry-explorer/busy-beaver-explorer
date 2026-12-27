import Budget
import TM.PowSieve

/-!
# A fast run of the counter model of 1RB1RF_1LC0RE_1RD0LC_0LB0RA_1LD1RD_1RB---

A state of `Model.lean` is a number `n0` and a list of groups.  `Sk` keeps the list in two parts: the groups `A` at the front, as
they are, and behind them the groups `cs`, which do not run out for many rounds.  Of these only the lengths at round 0 are
kept, the number `K` of rounds since then, and `R`, the value that the digits show.  A move of `step1` is one of

* a jump: the counter goes down at once to the last value before a group of `A` runs out (`low`, `jmp`);
* the bounce in which a group of `A` runs out and the next one joins the group before it (`merge`);
* the end of a round, three bounces (`rend`);
* a group moved from one part to the other (`popS`, `pushS`), with no bounce;
* one bounce of `bounceM`, when `cs` is empty.

`step1_ok`: every move is a run of the machine.  The number of steps is not counted: `n0` words `1110` right of the head cannot be
written in fewer than `n0` steps (`front_le`).
-/

namespace H40361

open TM

/-! ## The program -/

structure Sk where
  n0 : Nat
  A : List (Nat × Nat)
  R : Nat
  K : Nat
  P : Nat
  cs : List (Nat × Nat)
  deriving Repr

/-- The value of the counter: the digits of the list, then `r`. -/
def val (r : Nat) : List (Nat × Nat) → Nat
  | [] => r
  | g :: A => g.1 + 3 * val r A

/-- From the value `V` down to `low V A` no group of `A` runs out. -/
def low : Nat → List (Nat × Nat) → Nat
  | _, [] => 0
  | V, g :: A =>
    let W := V / 3
    let l := 3 * low W A
    if g.2 ≤ W then max l (3 * (W - g.2) + 1) else l

/-- The groups when the counter goes from `V` to `V'`, and what the counter behind them shows then. -/
def jmp : Nat → Nat → List (Nat × Nat) → List (Nat × Nat) × Nat
  | _, V', [] => ([], V')
  | V, V', g :: A =>
    let q := V / 3
    let q' := V' / 3
    let r := jmp q q' A
    ((V' % 3, g.2 - (q - q')) :: r.1, r.2)

/-- Passed groups, then a group that runs out and joins the next one to the group before it: what is added to `n0`, and the list. -/
def merge : List (Nat × Nat) → Option (Nat × List (Nat × Nat))
  | (1, 0) :: (1, n) :: A => some (n + 2, A)
  | (0, m + 1) :: (1, 0) :: (1, n) :: A => some (1, (2, m + 1 + n) :: A)
  | (0, m + 1) :: A => (merge A).map fun r => (r.1, (2, m) :: r.2)
  | _ => none

def zeros (A : List (Nat × Nat)) : Bool := A.all fun g => g.1 == 0 && g.2 != 0

def digs (A : List (Nat × Nat)) : Bool := A.all fun g => decide (g.1 < 3)

/-- The first group of `cs` goes to the end of `A`. -/
def popS (s : Sk) : Option Sk := match s.cs with
  | [] => none
  | c :: cs =>
    let p := s.P / 3
    let u := match cs with | [] => 2 * s.K | _ :: _ => s.K * p
    some { s with A := s.A ++ [(s.R % 3, c.1 - u - (p - 1 - s.R / 3))], R := s.R / 3, P := p, cs := cs }

/-- At the start of a round, the last group of `A` goes to `cs` if it lasts two rounds more. -/
def pushS (s : Sk) : Sk :=
  if s.R + 1 = s.P then
    match s.A.reverse with
    | (2, c) :: rA =>
      match s.cs with
      | [] => if s.P = 1 ∧ 6 ≤ c then { s with A := rA.reverse, R := 2, K := 0, P := 3, cs := [(c, c / 2)] } else s
      | (_, b) :: _ =>
        if 2 * s.P ≤ c then
          { s with A := rA.reverse, R := 3 * s.P - 1, P := 3 * s.P, cs := (c + s.K * s.P, min b (s.K + c / s.P)) :: s.cs }
        else s
    | _ => s
  else s

/-- The end of a round. -/
def rend (s : Sk) : Sk :=
  { s with n0 := 2, A := (2, s.n0) :: s.A.map (fun g => (2, g.2 - 1)), R := s.P - 1, K := s.K + 1 }

/-- One bounce, or a group taken from `cs`. -/
def slow (s : Sk) : Option Sk := match popS s with
  | some s' => some s'
  | none => match bounceM s.n0 s.A with
    | .next n0 A => some (pushS { s with n0 := n0, A := A })
    | _ => none

/-- A jump when empty groups end the list; with two of them the counter wraps. -/
def jumpZ (s : Sk) : Option Sk :=
  let rA := s.A.reverse.dropWhile (fun g => g == (0, 0))
  let k := s.A.length - rA.length
  let A := rA.reverse
  let r := if k = 2 then (match rA with | g :: _ => g.2 + 1 | [] => 0) else 0
  let V := val r A
  let V' := low V A
  if s.A = A ++ List.replicate k (0, 0) ∧ digs A = true ∧ V' < V then
    some { s with n0 := s.n0 + (V - V'), A := (jmp V V' A).1 ++ List.replicate k (0, 0) }
  else none

def live (s : Sk) : Bool := match s.cs with | [] => true | (_, b) :: _ => decide (s.K < b)

def step1 (s : Sk) : Option Sk :=
  if live s then
    let V := val s.R s.A
    let V' := low V s.A
    if V' < V ∧ digs s.A = true then
      let r := jmp V V' s.A
      some { s with n0 := s.n0 + (V - V'), A := r.1, R := r.2 }
    else match merge s.A with
    | some (n, A) => some { s with n0 := s.n0 + n, A := A }
    | none =>
      if s.cs.isEmpty then
        match jumpZ s with
        | some s' => some s'
        | none => slow s
      else if s.R = 0 ∧ zeros s.A = true then some (pushS (rend s)) else slow s
  else slow s

def frun : Nat → Sk → Option Sk
  | 0, s => some s
  | k + 1, s => match step1 s with
    | none => none
    | some s' => frun k s'

end H40361

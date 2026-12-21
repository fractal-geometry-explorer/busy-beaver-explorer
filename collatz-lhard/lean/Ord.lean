/-!
# Section 6: the walk with uncomputation decides ORD

The draft reduces Etessami's ORD (given a directed line on `n` vertices and vertices `a`, `b`: does `a` strictly
precede `b`?) to a fixed list of controlled swaps on labels `(v, d, f)`: vertex, direction bit, flag bit.  The token
starts at `(0, 0, 0)`; vertices `0` and `a` are exchanged; then `n` rounds each apply

1. for every edge `v → v'` and flag `f`, the transposition of `(v, 0, f)` and `(v', 1, f)`,
2. a flip of every direction bit,
3. a toggle of the flag at `(b, 0)` only;

then every vertex and direction operation is undone in reverse order (flag toggles are not undone).  The claim is that
the token ends at `(0, 0, 1)` when `a` strictly precedes `b` and at `(0, 0, 0)` otherwise.

All operations are permutations of the labels, so it is enough to follow the token.  The enabled edge swaps of one
round are disjoint (a line has in- and out-degree at most one), so their order does not matter.

* `ord_walk_small`: the claim for every line on `1 ≤ n ≤ 5` vertices (given as the order of its vertices) and every
  `a`, `b`: 3,447 cases, by Lean's kernel.  The draft's script checks up to six vertices (29,367 cases).  The proof for
  every line is `Collatz.Ord.walk_correct` in `../mathlib/CollatzLHard/OrdWalk.lean`.
-/

namespace Collatz.Ord

/-- Token position `(v, d, f)`. -/
structure Tok where
  v : Nat
  d : Nat
  f : Nat
  deriving DecidableEq, Repr

/-- The line visiting the vertices of `π` in order; `succ π v` and `pred π v` are its neighbours. -/
def succ? : List Nat → Nat → Option Nat
  | x :: y :: r, v => if x = v then some y else succ? (y :: r) v
  | _, _ => none

def pred? : List Nat → Nat → Option Nat
  | x :: y :: r, v => if y = v then some x else pred? (y :: r) v
  | _, _ => none

def swapV (a v : Nat) : Nat := if v = 0 then a else if v = a then 0 else v

/-- Step 1 of a round: the edge transpositions, followed for the token. -/
def edges (π : List Nat) (t : Tok) : Tok :=
  if t.d = 0 then
    match succ? π t.v with
    | some w => ⟨w, 1, t.f⟩
    | none => t
  else
    match pred? π t.v with
    | some u => ⟨u, 0, t.f⟩
    | none => t

def flip (t : Tok) : Tok := ⟨t.v, 1 - t.d, t.f⟩

def toggle (b : Nat) (t : Tok) : Tok := if t.v = b ∧ t.d = 0 then ⟨t.v, t.d, 1 - t.f⟩ else t

def rounds (π : List Nat) (b : Nat) : Nat → Tok → Tok
  | 0, t => t
  | k + 1, t => rounds π b k (toggle b (flip (edges π t)))

/-- Undo the vertex and direction operations of `k` rounds, last round first. -/
def undo (π : List Nat) : Nat → Tok → Tok
  | 0, t => t
  | k + 1, t => undo π k (edges π (flip t))

def walk (π : List Nat) (a b : Nat) : Tok :=
  let n := π.length
  let t := rounds π b n ⟨swapV a 0, 0, 0⟩
  let t := undo π n t
  ⟨swapV a t.v, t.d, t.f⟩

/-- `a` strictly precedes `b` on the line `π`. -/
def precedes (π : List Nat) (a b : Nat) : Bool := decide (π.idxOf a < π.idxOf b)

/-- All orderings of a list. -/
def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: r => (perms r).flatMap fun p => (List.range (p.length + 1)).map fun i => p.take i ++ x :: p.drop i

def check (n : Nat) : Bool :=
  (perms (List.range n)).all fun π =>
    (List.range n).all fun a => (List.range n).all fun b =>
      walk π a b == ⟨0, 0, if precedes π a b then 1 else 0⟩

theorem ord_walk_small : check 1 ∧ check 2 ∧ check 3 ∧ check 4 ∧ check 5 := by decide +kernel

end Collatz.Ord

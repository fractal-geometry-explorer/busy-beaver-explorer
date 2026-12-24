import SweepRule

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: a halt needs the last long unit to be used up

`SweepRule.lean` proves the rule `sweep` on lists of units.  Here: the lists of the run from blank tape have a pattern
(`Inv`): any three neighbouring units, with sizes exact below 4 and known mod 3 from there on, are among 836 triples
(`gmask`).  `sweep_inv`: a sweep has a rule for every list with the pattern, and keeps the pattern, unless the list is
`Short`: only boundaries up to the right end, and the last unit before the end one smaller than 4.  So
`halt_needs_short`: a halt from blank tape needs a `Short` list first.

The way back over a list is followed by a finite automaton (`State`).  Its reachable states (`states`) and the triples
were found by a search; that they are closed is checked by the kernel (`states_ok`, `stops_ok`, `suffix_ok`).
-/

namespace H72026.Sweep

/-! ## Sizes up to a class -/

/-- Exact below 4, mod 3 (as 4, 5, 6) from 4 on. -/
def cl (u : Nat) : Nat := if u < 4 then u else 4 + (u - 4) % 3

/-- Can u + g - s have class `c`, when u and g have the classes `a` and `b`? -/
def may (a b s c : Nat) : Bool :=
  if a < 4 ∧ b < 4 then c == cl (a + b - s)
  else c % 3 == (a + b + 2 * s) % 3 && (min a 4 + min b 4 ≤ c + s || 4 ≤ c)

theorem may_ok {u g s : Nat} (h : s ≤ u + g) : may (cl u) (cl g) s (cl (u + g - s)) = true := by
  unfold may
  split
  case isTrue h1 =>
    have hu : cl u = u := by have := h1.1; unfold cl at this ⊢; split at this <;> simp_all <;> omega
    have hg : cl g = g := by have := h1.2; unfold cl at this ⊢; split at this <;> simp_all <;> omega
    simp [hu, hg]
  case isFalse h1 =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, decide_eq_true_eq]
    unfold cl at h1 ⊢
    constructor
    · split <;> split <;> split <;> omega
    · split <;> split <;> split <;> omega

theorem cl_lt (u : Nat) : cl u < 7 := by unfold cl; split <;> omega

/-- The class of the nearest unit to the left, if there is one. -/
abbrev Ctx := Option Nat
def nb : List Nat → Ctx
  | [] => none
  | u :: _ => some (cl u)

/-- The two nearest units as a list. -/
def back2 (c2 c1 : Ctx) : List Nat :=
  match c1, c2 with
  | none, _ => []
  | some u, none => [u]
  | some u, some v => [u, v]

theorem cl_mod (u : Nat) : cl u % 3 = u % 3 := by unfold cl; split <;> omega

theorem turn_cl (us : List Nat) : turn (back2 (nb us.tail) (nb us)) = turn us := by
  match us with
  | [] => rfl
  | [_] => rfl
  | v :: w :: r =>
    have e2 : (3 ≤ cl v) = (3 ≤ v) := by unfold cl; split <;> simp <;> omega
    simp only [nb, List.tail, back2, turn, cl_mod, e2]

theorem next_cl (z : Z) (u : Nat) (us : List Nat) : next z u us = next z (cl u) (back2 (nb us.tail) (nb us)) := by
  have h2 : (3 ≤ cl u) = (3 ≤ u) := by unfold cl; split <;> simp <;> omega
  have h3 : (4 ≤ cl u) = (4 ≤ u) := by unfold cl; split <;> simp <;> omega
  simp only [next, cl_mod, h2, h3, turn_cl]

theorem atLeft_cl (z : Z) (u : Nat) : atLeft z u = atLeft z (cl u) := by
  have h2 : (cl u < 3) = (u < 3) := by unfold cl; split <;> simp <;> omega
  simp only [atLeft, cl_mod, h2]

def ab (i : Item) : Item := ⟨i.m, cl i.u⟩

/-! ## Triples of neighbours -/

def Mark.code : Mark → Nat
  | .I => 0 | .S => 1 | .T => 2 | .E => 3

/-- 0 for nothing, else the number of the class of the unit. -/
def code : Option Item → Nat
  | none => 0
  | some i => 1 + 7 * i.m.code + i.u

/-- The allowed triples, one bit each. -/
def gmask : Nat :=
  0x25276000000000000000000949d80000000002424600000000000000000090918000000000000000002424602400024000010d80000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000000000000090918000000000000000002424602400024000010d80000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000000000000090918000000000000000002424602400024000010d80000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000000000000090918000000000000000002424602400024000010d80000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000000000000090918000000000000000002424602400024000010d80000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000000000000000000000000000090918000000000000000002424600000000000000000000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000000000000000000000000000090918000000000000000002424600000000000000000000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000000000000000000000000000090918000000000000000002424600000000000000000000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000000000000000000000000000090918000000000000000002424600000000000000000000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000000000000000000000000000090918000000000000000002424600000000000000000000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000000000000000000000000000090918000000000000000002424600000000000000000000000090000900000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000040000000090918000000000000000002424602425276000010d80000000090949d80000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000040000000090918000000000000000002424602425276000010d80000000090949d80000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000002425276000010d80000000090949d80000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000000000000000000949d80000000002424600000000000000000090918000000000000000002424602425276000010d80000000090949d80000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040000000000000000000000000000000000002425276000010d80000000090949d80000436000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025276000949d80000000000000000000000000000000000000000000000090918002424600000000000000000000000000000000000436090949d82400436000000000000000000000000000000003030e0

/-- The triple is one of the 836 (`none` stands left of the first unit). -/
def tri (a b : Option Item) (c : Item) : Bool := gmask.testBit (900 * code a + 30 * code b + code (some c))

/-- Reading to the right from two known neighbours: every triple is allowed, and the list ends with the unit `E`. -/
def Good : Option Item → Option Item → List Item → Prop
  | _, b, [] => ∃ u, b = some ⟨.E, u⟩
  | a, b, x :: r => tri a b (ab x) = true ∧ Good b (some (ab x)) r

/-- The pattern. -/
def Inv (its : List Item) : Prop := Good none none its

def lift : Ctx → Option Item := Option.map fun u => ⟨.I, u⟩

def pmask : Nat := 0x6c6c6c6c6c000070

/-- The pair can occur among the boundary units that start a list. -/
def pre2 (c : Ctx) (u : Nat) : Bool := pmask.testBit (8 * code (lift c) + u)

/-- The boundary units left of a point, right to left, with their triples. -/
def Pre : List Nat → Prop
  | [] => True
  | u :: us => tri (lift (nb us.tail)) (lift (nb us)) ⟨.I, cl u⟩ = true ∧ pre2 (nb us) (cl u) = true ∧ Pre us

/-! ## The way back as an automaton -/

structure State where
  z : Z
  /-- pending mark and growth on the right side (class) -/
  m : Mark
  g : Nat
  /-- the next unit to the left, and the present one -/
  c1 : Ctx
  u : Nat
  /-- the two finished units to the right -/
  p1 : Option Item
  p2 : Option Item
  deriving DecidableEq

def Z.code : Z → Nat
  | P3 => 0 | P6 => 1 | Q => 2 | R => 3 | F => 4 | S => 5 | T => 6 | E => 7

def State.key (s : State) : Nat :=
  (((((s.z.code * 4 + s.m.code) * 8 + s.g) * 8 + code (lift s.c1)) * 8 + s.u) * 32 + code s.p1) * 32 + code s.p2

/-- A search tree. -/
inductive Tree where
  | nil
  | node (s : State) (l r : Tree)

def Tree.mem (s : State) (k : Nat) : Tree → Bool
  | nil => false
  | node t l r => if k < t.key then l.mem s k else if t.key < k then r.mem s k else t == s

def Tree.all (p : State → Bool) : Tree → Bool
  | nil => true
  | node t l r => p t && l.all p && r.all p

theorem Tree.mem_all {p : State → Bool} {s : State} {k : Nat} : ∀ {t : Tree}, t.all p = true → t.mem s k = true → p s = true
  | nil, _, h => by simp [Tree.mem] at h
  | node t l r, ha, h => by
    simp only [Tree.all, Bool.and_eq_true] at ha
    simp only [Tree.mem] at h
    split at h
    · exact mem_all ha.1.2 h
    split at h
    · exact mem_all ha.2 h
    · simp only [beq_iff_eq] at h; exact h ▸ ha.1.1

section
local notation "n" => none
local notation "s" => some
def st0000000 : Tree :=
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st0000001 : Tree :=
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))))

def st000000 : Tree :=
.node ⟨.P3, .S, 1, n, 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩ st0000000 st0000001

def st0000010 : Tree :=
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))))

def st0000011 : Tree :=
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))))

def st000001 : Tree :=
.node ⟨.P3, .S, 1, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩ st0000010 st0000011

def st00000 : Tree :=
.node ⟨.P3, .S, 1, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩ st000000 st000001

def st0000100 : Tree :=
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))))

def st0000101 : Tree :=
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st000010 : Tree :=
.node ⟨.P3, .S, 1, (s 2), 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩ st0000100 st0000101

def st0000110 : Tree :=
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))))

def st0000111 : Tree :=
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))))

def st000011 : Tree :=
.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩ st0000110 st0000111

def st00001 : Tree :=
.node ⟨.P3, .S, 1, (s 3), 2, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩ st000010 st000011

def st0000 : Tree :=
.node ⟨.P3, .S, 1, (s 2), 2, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩ st00000 st00001

def st0001000 : Tree :=
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st0001001 : Tree :=
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)))))

def st000100 : Tree :=
.node ⟨.P3, .S, 1, (s 4), 2, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩ st0001000 st0001001

def st0001010 : Tree :=
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)))))

def st0001011 : Tree :=
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st000101 : Tree :=
.node ⟨.P3, .S, 1, (s 5), 2, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩ st0001010 st0001011

def st00010 : Tree :=
.node ⟨.P3, .S, 1, (s 4), 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩ st000100 st000101

def st0001100 : Tree :=
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))))

def st0001101 : Tree :=
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st000110 : Tree :=
.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩ st0001100 st0001101

def st0001110 : Tree :=
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))))

def st0001111 : Tree :=
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)))))

def st000111 : Tree :=
.node ⟨.P3, .S, 1, (s 6), 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩ st0001110 st0001111

def st00011 : Tree :=
.node ⟨.P3, .S, 1, (s 6), 2, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩ st000110 st000111

def st0001 : Tree :=
.node ⟨.P3, .S, 1, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩ st00010 st00011

def st000 : Tree :=
.node ⟨.P3, .S, 1, (s 3), 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩ st0000 st0001

def st0010000 : Tree :=
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st0010001 : Tree :=
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))))

def st001000 : Tree :=
.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st0010000 st0010001

def st0010010 : Tree :=
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0010011 : Tree :=
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st001001 : Tree :=
.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0010010 st0010011

def st00100 : Tree :=
.node ⟨.P6, .I, 3, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩ st001000 st001001

def st0010100 : Tree :=
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))))

def st0010101 : Tree :=
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st001010 : Tree :=
.node ⟨.P6, .I, 3, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩ st0010100 st0010101

def st0010110 : Tree :=
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st0010111 : Tree :=
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st001011 : Tree :=
.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩ st0010110 st0010111

def st00101 : Tree :=
.node ⟨.P6, .I, 3, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩ st001010 st001011

def st0010 : Tree :=
.node ⟨.P6, .I, 3, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩ st00100 st00101

def st0011000 : Tree :=
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0011001 : Tree :=
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))))

def st001100 : Tree :=
.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩ st0011000 st0011001

def st0011010 : Tree :=
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0011011 : Tree :=
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st001101 : Tree :=
.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩ st0011010 st0011011

def st00110 : Tree :=
.node ⟨.P6, .I, 3, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩ st001100 st001101

def st0011100 : Tree :=
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))))

def st0011101 : Tree :=
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))))

def st001110 : Tree :=
.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩ st0011100 st0011101

def st0011110 : Tree :=
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))))

def st0011111 : Tree :=
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st001111 : Tree :=
.node ⟨.P6, .I, 3, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩ st0011110 st0011111

def st00111 : Tree :=
.node ⟨.P6, .I, 3, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩ st001110 st001111

def st0011 : Tree :=
.node ⟨.P6, .I, 3, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩ st00110 st00111

def st001 : Tree :=
.node ⟨.P6, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩ st0010 st0011

def st00 : Tree :=
.node ⟨.P6, .I, 3, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩ st000 st001

def st0100000 : Tree :=
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st0100001 : Tree :=
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st010000 : Tree :=
.node ⟨.Q, .I, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩ st0100000 st0100001

def st0100010 : Tree :=
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st0100011 : Tree :=
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st010001 : Tree :=
.node ⟨.Q, .I, 3, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩ st0100010 st0100011

def st01000 : Tree :=
.node ⟨.Q, .I, 3, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩ st010000 st010001

def st0100100 : Tree :=
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st0100101 : Tree :=
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st010010 : Tree :=
.node ⟨.Q, .I, 3, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩ st0100100 st0100101

def st0100110 : Tree :=
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st0100111 : Tree :=
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st010011 : Tree :=
.node ⟨.Q, .I, 3, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩ st0100110 st0100111

def st01001 : Tree :=
.node ⟨.Q, .I, 3, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩ st010010 st010011

def st0100 : Tree :=
.node ⟨.Q, .I, 3, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩ st01000 st01001

def st0101000 : Tree :=
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st0101001 : Tree :=
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st010100 : Tree :=
.node ⟨.Q, .I, 3, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩ st0101000 st0101001

def st0101010 : Tree :=
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st0101011 : Tree :=
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st010101 : Tree :=
.node ⟨.Q, .I, 3, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩ st0101010 st0101011

def st01010 : Tree :=
.node ⟨.Q, .I, 3, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩ st010100 st010101

def st0101100 : Tree :=
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))))

def st0101101 : Tree :=
(.node ⟨.R, .I, 2, n, 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, n, 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil)))))

def st010110 : Tree :=
.node ⟨.R, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩ st0101100 st0101101

def st0101110 : Tree :=
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0101111 : Tree :=
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st010111 : Tree :=
.node ⟨.R, .I, 2, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0101110 st0101111

def st01011 : Tree :=
.node ⟨.R, .I, 2, (s 2), 2, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩ st010110 st010111

def st0101 : Tree :=
.node ⟨.Q, .I, 3, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩ st01010 st01011

def st010 : Tree :=
.node ⟨.Q, .I, 3, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩ st0100 st0101

def st0110000 : Tree :=
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0110001 : Tree :=
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 3, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil)))))

def st011000 : Tree :=
.node ⟨.R, .I, 2, (s 3), 2, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0110000 st0110001

def st0110010 : Tree :=
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0110011 : Tree :=
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st011001 : Tree :=
.node ⟨.R, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0110010 st0110011

def st01100 : Tree :=
.node ⟨.R, .I, 2, (s 3), 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩ st011000 st011001

def st0110100 : Tree :=
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0110101 : Tree :=
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 4), 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil)))))

def st011010 : Tree :=
.node ⟨.R, .I, 2, (s 4), 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0110100 st0110101

def st0110110 : Tree :=
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0110111 : Tree :=
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st011011 : Tree :=
.node ⟨.R, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0110110 st0110111

def st01101 : Tree :=
.node ⟨.R, .I, 2, (s 5), 2, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩ st011010 st011011

def st0110 : Tree :=
.node ⟨.R, .I, 2, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩ st01100 st01101

def st0111000 : Tree :=
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0111001 : Tree :=
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 3, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil)))))

def st011100 : Tree :=
.node ⟨.R, .I, 2, (s 6), 2, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0111000 st0111001

def st0111010 : Tree :=
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0111011 : Tree :=
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))))

def st011101 : Tree :=
.node ⟨.R, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0111010 st0111011

def st01110 : Tree :=
.node ⟨.R, .I, 2, (s 6), 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩ st011100 st011101

def st0111100 : Tree :=
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st0111101 : Tree :=
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))))

def st011110 : Tree :=
.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st0111100 st0111101

def st0111110 : Tree :=
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st0111111 : Tree :=
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st011111 : Tree :=
.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st0111110 st0111111

def st01111 : Tree :=
.node ⟨.R, .T, 1, (s 2), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩ st011110 st011111

def st0111 : Tree :=
.node ⟨.R, .T, 1, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩ st01110 st01111

def st011 : Tree :=
.node ⟨.R, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩ st0110 st0111

def st01 : Tree :=
.node ⟨.R, .I, 2, (s 2), 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩ st010 st011

def st0 : Tree :=
.node ⟨.Q, .I, 3, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩ st00 st01

def st1000000 : Tree :=
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st1000001 : Tree :=
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)))))

def st100000 : Tree :=
.node ⟨.R, .T, 1, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩ st1000000 st1000001

def st1000010 : Tree :=
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st1000011 : Tree :=
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)))))

def st100001 : Tree :=
.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩ st1000010 st1000011

def st10000 : Tree :=
.node ⟨.R, .T, 1, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩ st100000 st100001

def st1000100 : Tree :=
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st1000101 : Tree :=
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st100010 : Tree :=
.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩ st1000100 st1000101

def st1000110 : Tree :=
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)))))

def st1000111 : Tree :=
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st100011 : Tree :=
.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩ st1000110 st1000111

def st10001 : Tree :=
.node ⟨.R, .T, 1, (s 4), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩ st100010 st100011

def st1000 : Tree :=
.node ⟨.R, .T, 1, (s 4), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩ st10000 st10001

def st1001000 : Tree :=
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st1001001 : Tree :=
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st100100 : Tree :=
.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩ st1001000 st1001001

def st1001010 : Tree :=
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st1001011 : Tree :=
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st100101 : Tree :=
.node ⟨.R, .T, 1, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩ st1001010 st1001011

def st10010 : Tree :=
.node ⟨.R, .T, 1, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩ st100100 st100101

def st1001100 : Tree :=
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st1001101 : Tree :=
(.node ⟨.F, .S, 0, (s 4), 6, (s ⟨.E, 4⟩), n⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.F, .S, 0, (s 2), 6, (s ⟨.E, 4⟩), n⟩
(.node ⟨.F, .S, 0, n, 5, (s ⟨.E, 4⟩), n⟩
(.node ⟨.F, .S, 0, n, 4, (s ⟨.E, 4⟩), n⟩
.nil .nil) (.node ⟨.F, .S, 0, (s 2), 3, (s ⟨.E, 4⟩), n⟩
.nil .nil)) (.node ⟨.F, .S, 0, (s 3), 6, (s ⟨.E, 4⟩), n⟩
(.node ⟨.F, .S, 0, (s 3), 3, (s ⟨.E, 4⟩), n⟩
.nil .nil) (.node ⟨.F, .S, 0, (s 4), 3, (s ⟨.E, 4⟩), n⟩
.nil .nil)))) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.F, .S, 0, (s 6), 6, (s ⟨.E, 4⟩), n⟩
(.node ⟨.F, .S, 0, (s 5), 6, (s ⟨.E, 4⟩), n⟩
(.node ⟨.F, .S, 0, (s 5), 3, (s ⟨.E, 4⟩), n⟩
.nil .nil) (.node ⟨.F, .S, 0, (s 6), 3, (s ⟨.E, 4⟩), n⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st100110 : Tree :=
.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩ st1001100 st1001101

def st1001110 : Tree :=
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st1001111 : Tree :=
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st100111 : Tree :=
.node ⟨.S, .I, 2, n, 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩ st1001110 st1001111

def st10011 : Tree :=
.node ⟨.S, .I, 2, n, 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩ st100110 st100111

def st1001 : Tree :=
.node ⟨.R, .T, 1, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩ st10010 st10011

def st100 : Tree :=
.node ⟨.R, .T, 1, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩ st1000 st1001

def st1010000 : Tree :=
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 2), 4, (s ⟨.E, 5⟩), n⟩
(.node ⟨.S, .I, 2, (s 2), 4, (s ⟨.E, 2⟩), n⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st1010001 : Tree :=
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))))

def st101000 : Tree :=
.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st1010000 st1010001

def st1010010 : Tree :=
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))))

def st1010011 : Tree :=
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st101001 : Tree :=
.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩ st1010010 st1010011

def st10100 : Tree :=
.node ⟨.S, .I, 2, (s 3), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩ st101000 st101001

def st1010100 : Tree :=
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 4), 4, (s ⟨.E, 5⟩), n⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 4), 4, (s ⟨.E, 2⟩), n⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st1010101 : Tree :=
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 4, (s ⟨.E, 2⟩), n⟩
(.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 4, (s ⟨.E, 5⟩), n⟩
.nil .nil)))))

def st101010 : Tree :=
.node ⟨.S, .I, 2, (s 5), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩ st1010100 st1010101

def st1010110 : Tree :=
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)))))

def st1010111 : Tree :=
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st101011 : Tree :=
.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩ st1010110 st1010111

def st10101 : Tree :=
.node ⟨.S, .I, 2, (s 5), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩ st101010 st101011

def st1010 : Tree :=
.node ⟨.S, .I, 2, (s 3), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩ st10100 st10101

def st1011000 : Tree :=
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))))

def st1011001 : Tree :=
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 4, (s ⟨.E, 2⟩), n⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 4, (s ⟨.E, 5⟩), n⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))))

def st101100 : Tree :=
.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩ st1011000 st1011001

def st1011010 : Tree :=
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st1011011 : Tree :=
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 5, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st101101 : Tree :=
.node ⟨.T, .I, 4, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st1011010 st1011011

def st10110 : Tree :=
.node ⟨.S, .I, 2, (s 6), 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩ st101100 st101101

def st1011100 : Tree :=
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, n, 6, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st1011101 : Tree :=
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st101110 : Tree :=
.node ⟨.T, .I, 4, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st1011100 st1011101

def st1011110 : Tree :=
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st1011111 : Tree :=
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.S, 4⟩), (s ⟨.E, 4⟩)⟩
(.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))))

def st101111 : Tree :=
.node ⟨.T, .I, 4, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st1011110 st1011111

def st10111 : Tree :=
.node ⟨.T, .I, 4, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st101110 st101111

def st1011 : Tree :=
.node ⟨.T, .I, 4, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩ st10110 st10111

def st101 : Tree :=
.node ⟨.S, .I, 2, (s 6), 3, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩ st1010 st1011

def st10 : Tree :=
.node ⟨.S, .I, 2, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩ st100 st101

def st1100000 : Tree :=
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.E, 5⟩), n⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 5, n, 5, (s ⟨.E, 2⟩), n⟩
.nil .nil)) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))))

def st1100001 : Tree :=
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.E, 2⟩), n⟩
(.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, n, 6, (s ⟨.E, 5⟩), n⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)))))

def st110000 : Tree :=
.node ⟨.T, .I, 5, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩ st1100000 st1100001

def st1100010 : Tree :=
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.E, 5⟩), n⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.E, 2⟩), n⟩
(.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.E, 5⟩), n⟩
(.node ⟨.T, .I, 5, (s 5), 4, (s ⟨.E, 2⟩), n⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st1100011 : Tree :=
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.E, 2⟩), n⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.E, 5⟩), n⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st110001 : Tree :=
.node ⟨.T, .I, 5, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.S, 3⟩)⟩ st1100010 st1100011

def st11000 : Tree :=
.node ⟨.T, .I, 5, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩ st110000 st110001

def st1100100 : Tree :=
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)))))

def st1100101 : Tree :=
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, n, 6, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st110010 : Tree :=
.node ⟨.T, .S, 2, n, 6, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩ st1100100 st1100101

def st1100110 : Tree :=
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st1100111 : Tree :=
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st110011 : Tree :=
.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩ st1100110 st1100111

def st11001 : Tree :=
.node ⟨.T, .S, 2, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩ st110010 st110011

def st1100 : Tree :=
.node ⟨.T, .S, 2, n, 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩ st11000 st11001

def st1101000 : Tree :=
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st1101001 : Tree :=
(.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st110100 : Tree :=
.node ⟨.T, .S, 2, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩ st1101000 st1101001

def st1101010 : Tree :=
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 5, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st1101011 : Tree :=
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 5, n, 6, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)))))

def st110101 : Tree :=
.node ⟨.T, .S, 5, n, 6, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩ st1101010 st1101011

def st11010 : Tree :=
.node ⟨.T, .S, 5, n, 5, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩ st110100 st110101

def st1101100 : Tree :=
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st1101101 : Tree :=
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st110110 : Tree :=
.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩ st1101100 st1101101

def st1101110 : Tree :=
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 2⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.S, 5⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st1101111 : Tree :=
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 6⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st110111 : Tree :=
.node ⟨.T, .S, 5, (s 6), 4, (s ⟨.T, 3⟩), (s ⟨.S, 3⟩)⟩ st1101110 st1101111

def st11011 : Tree :=
.node ⟨.T, .S, 5, (s 5), 4, (s ⟨.T, 6⟩), (s ⟨.I, 5⟩)⟩ st110110 st110111

def st1101 : Tree :=
.node ⟨.T, .S, 5, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩ st11010 st11011

def st110 : Tree :=
.node ⟨.T, .S, 2, (s 5), 4, (s ⟨.T, 3⟩), (s ⟨.T, 4⟩)⟩ st1100 st1101

def st1110000 : Tree :=
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st1110001 : Tree :=
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st111000 : Tree :=
.node ⟨.T, .T, 3, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩ st1110000 st1110001

def st1110010 : Tree :=
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, n, 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st1110011 : Tree :=
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)))))

def st111001 : Tree :=
.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩ st1110010 st1110011

def st11100 : Tree :=
.node ⟨.T, .T, 3, n, 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩ st111000 st111001

def st1110100 : Tree :=
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st1110101 : Tree :=
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st111010 : Tree :=
.node ⟨.T, .T, 3, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩ st1110100 st1110101

def st1110110 : Tree :=
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st1110111 : Tree :=
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)))))

def st111011 : Tree :=
.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩ st1110110 st1110111

def st11101 : Tree :=
.node ⟨.T, .T, 3, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩ st111010 st111011

def st1110 : Tree :=
.node ⟨.T, .T, 3, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩ st11100 st11101

def st1111000 : Tree :=
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st1111001 : Tree :=
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)))))

def st111100 : Tree :=
.node ⟨.T, .T, 6, n, 5, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩ st1111000 st1111001

def st1111010 : Tree :=
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 6, n, 6, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)))))

def st1111011 : Tree :=
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)))))

def st111101 : Tree :=
.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩ st1111010 st1111011

def st11110 : Tree :=
.node ⟨.T, .T, 6, n, 6, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩ st111100 st111101

def st1111100 : Tree :=
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)))))

def st1111101 : Tree :=
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)))))

def st111110 : Tree :=
.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩ st1111100 st1111101

def st1111110 : Tree :=
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.S, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 2⟩), (s ⟨.S, 4⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 3⟩), (s ⟨.E, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 5⟩), (s ⟨.I, 6⟩)⟩
.nil .nil)))) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.I, 6⟩), (s ⟨.E, 2⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.T, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 0⟩), (s ⟨.T, 3⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.I, 4⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.S, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.S, 2⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.T, 3⟩)⟩
.nil .nil)))))

def st1111111 : Tree :=
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.T, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.S, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.I, 5⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.I, 4⟩)⟩
.nil .nil) .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.S, 5⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 2⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 6⟩), (s ⟨.T, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 3⟩)⟩
.nil .nil))) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.S, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.S, 0⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.I, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.S, 3⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.T, 4⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 1⟩), (s ⟨.T, 1⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 2⟩)⟩
.nil .nil)))) (.node ⟨.E, .E, 2, (s 3), 2, n, n⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 6⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.I, 5⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.S, 0⟩)⟩
.nil .nil)) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.T, 1⟩)⟩
(.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.S, 6⟩)⟩
.nil .nil) (.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.T, 4⟩), (s ⟨.T, 4⟩)⟩
.nil .nil))) (.node ⟨.E, .E, 2, (s 5), 2, n, n⟩
(.node ⟨.E, .E, 2, (s 4), 2, n, n⟩
(.node ⟨.E, .E, 2, (s 3), 5, n, n⟩
.nil .nil) (.node ⟨.E, .E, 2, (s 4), 5, n, n⟩
.nil .nil)) (.node ⟨.E, .E, 2, (s 6), 2, n, n⟩
(.node ⟨.E, .E, 2, (s 5), 5, n, n⟩
.nil .nil) (.node ⟨.E, .E, 2, (s 6), 5, n, n⟩
.nil .nil)))))

def st111111 : Tree :=
.node ⟨.T, .T, 6, (s 6), 4, (s ⟨.S, 3⟩), (s ⟨.T, 6⟩)⟩ st1111110 st1111111

def st11111 : Tree :=
.node ⟨.T, .T, 6, (s 5), 4, (s ⟨.T, 4⟩), (s ⟨.S, 3⟩)⟩ st111110 st111111

def st1111 : Tree :=
.node ⟨.T, .T, 6, (s 3), 4, (s ⟨.T, 1⟩), (s ⟨.I, 5⟩)⟩ st11110 st11111

def st111 : Tree :=
.node ⟨.T, .T, 6, n, 5, (s ⟨.I, 6⟩), (s ⟨.I, 3⟩)⟩ st1110 st1111

def st11 : Tree :=
.node ⟨.T, .T, 3, n, 5, (s ⟨.S, 0⟩), (s ⟨.S, 2⟩)⟩ st110 st111

def st1 : Tree :=
.node ⟨.T, .I, 5, n, 5, (s ⟨.I, 3⟩), (s ⟨.I, 3⟩)⟩ st10 st11

def st : Tree :=
.node ⟨.R, .T, 1, (s 2), 6, (s ⟨.T, 4⟩), (s ⟨.I, 3⟩)⟩ st0 st1
end

/-- The states of the way back: 4229. -/
def states : Tree := st


def isState (s : State) : Bool := states.mem s s.key

/-- The unit the state stands on, as it was before the sweep. -/
def letter (z : Z) (u : Nat) : Item :=
  ⟨match z with | .S => .S | .T => .T | .E => .E | _ => .I, u⟩

/-- `x` may stand before `p1`, `p2` (`none` where the list has ended). -/
def fol (x : Item) (p1 p2 : Option Item) : Bool :=
  match p1, p2 with
  | some a, some b => tri (some x) (some a) b
  | some a, none => a.m == .E
  | none, _ => x.m == .E

def opt (p : Item → Bool) : Option Item → Bool
  | none => true
  | some a => p a

def classes : List Nat := [0, 1, 2, 3, 4, 5, 6]
def ctxs : List Ctx := none :: classes.map some
def items : List Item := [Mark.I, .S, .T, .E].flatMap fun m => classes.map (⟨m, ·⟩)
def opts : List (Option Item) := none :: items.map some

theorem mem_classes (u : Nat) : cl u ∈ classes := by
  have := cl_lt u
  simp only [classes, List.mem_cons, List.not_mem_nil, or_false]; omega

/-- A state goes on to states of the list, or ends well at the left end, whatever is further left. -/
def good (s : State) : Bool :=
  if s.z = .F ∧ (s.u < 4 ∨ s.c1 = none) then true else
  match s.c1 with
  | none =>
    match atLeft s.z s.u with
    | none => false
    | some 0 => classes.all fun v => !may s.u s.g 3 v ||
        (tri none none ⟨.I, 5⟩ && tri none (some ⟨.I, 5⟩) ⟨s.m, v⟩ &&
          opt (tri (some ⟨.I, 5⟩) (some ⟨s.m, v⟩)) s.p1 && fol ⟨s.m, v⟩ s.p1 s.p2)
    | some (e + 1) => classes.all fun w => !may s.u (e + 1) 0 w || classes.all fun v => !may w s.g 0 v ||
        (tri none none ⟨s.m, v⟩ && opt (tri none (some ⟨s.m, v⟩)) s.p1 && fol ⟨s.m, v⟩ s.p1 s.p2)
  | some a => ctxs.all fun c2 => !pre2 c2 a || (!tri (lift c2) (some ⟨.I, a⟩) (letter s.z s.u) ||
    match next s.z s.u (back2 c2 (some a)) with
    | none => false
    | some z' => decide (z'.g ≤ min s.u 4 + min s.g 4) && (z' != .F || s.z == .E) &&
      classes.all fun v => !may s.u s.g z'.g v ||
        (fol ⟨s.m, v⟩ s.p1 s.p2 && isState ⟨z', z'.mk, z'.g, c2, a, some ⟨s.m, v⟩, s.p1⟩))

theorem states_ok : states.all good = true := by decide +kernel

/-! ### The stops: every sweep starts in a state of the list -/

/-- Stop at `S` with text before it. -/
def stopS : Bool := ctxs.all fun c1 => classes.all fun u => u == 0 || items.all fun y =>
  !tri (lift c1) (some ⟨.S, u⟩) y || (decide (2 ≤ y.u) && opts.all fun r => !fol ⟨.S, u⟩ (some y) r ||
    classes.all fun v => !may y.u 0 2 v || isState ⟨.S, .I, 2, c1, u, some ⟨y.m, v⟩, r⟩)
/-- Stop at an `S` right after a boundary. -/
def stopS0 : Bool := ctxs.all fun c2 => ctxs.all fun c1 => !tri (lift c2) (lift c1) ⟨.S, 0⟩ || items.all fun y =>
  !tri (lift c1) (some ⟨.S, 0⟩) y || (decide (2 ≤ y.u) && opts.all fun r => !fol ⟨.S, 0⟩ (some y) r ||
    match c1 with
    | none => false
    | some a => classes.all fun v => !may y.u 0 2 v || isState ⟨.R, .T, 1, c2, a, some ⟨y.m, v⟩, r⟩)
/-- Stop at a `T` with one pair before it. -/
def stopT1 : Bool := ctxs.all fun c2 => ctxs.all fun c1 => !tri (lift c2) (lift c1) ⟨.T, 1⟩ || items.all fun y =>
  !tri (lift c1) (some ⟨.T, 1⟩) y || opts.all fun r => !fol ⟨.T, 1⟩ (some y) r ||
    match c1 with
    | none => false
    | some a =>
      if turn (back2 c2 (some a)) = .P6 then isState ⟨.P6, .I, 3, c2, a, some y, r⟩
      else classes.all fun v => !may y.u 2 0 v || isState ⟨.P3, .S, 1, c2, a, some ⟨y.m, v⟩, r⟩
/-- Any other stop at a `T`. -/
def stopT : Bool := ctxs.all fun c1 => classes.all fun u => u == 1 || items.all fun y =>
  !tri (lift c1) (some ⟨.T, u⟩) y || opts.all fun r => !fol ⟨.T, u⟩ (some y) r || opts.all fun r' =>
    !(match r with | none => r' == none | some b => fol y (some b) r') ||
      classes.all fun v => !may y.u 2 0 v || isState ⟨.T, y.m, v, c1, u, r, r'⟩
/-- Turn at the right end. -/
def stopE : Bool := ctxs.all fun c2 => ctxs.all fun c1 => classes.all fun u =>
  !tri (lift c2) (lift c1) ⟨.E, u⟩ || isState ⟨.E, .E, 2, c1, u, none, none⟩
/-- The pairs of the first boundary units are closed. -/
def preB : Bool := (classes.all fun u => !tri none none ⟨.I, u⟩ || pre2 none u) &&
  ctxs.all fun c => classes.all fun a => !pre2 c a || classes.all fun u => !tri (lift c) (some ⟨.I, a⟩) ⟨.I, u⟩ || pre2 (some a) u
/-- Nothing follows an `E`. -/
def endE : Bool := opts.all fun a => classes.all fun u => items.all fun y => !tri a (some ⟨.E, u⟩) y
/-- The first unit right of the stop, made smaller by 2 (after an `S`) or larger by 2 (after a `T`), still fits. -/
def suffix (m : Mark) (g s : Nat) : Bool := classes.all fun u => items.all fun y => items.all fun a =>
  !tri (some ⟨m, u⟩) (some y) a || items.all fun b => !tri (some y) (some a) b ||
    classes.all fun v => !may y.u g s v || tri (some ⟨y.m, v⟩) (some a) b

theorem stopS_ok : stopS = true := by decide +kernel
theorem stopS0_ok : stopS0 = true := by decide +kernel
theorem stopT1_ok : stopT1 = true := by decide +kernel
theorem stopT_ok : stopT = true := by decide +kernel
theorem stopE_ok : stopE = true := by decide +kernel
theorem preB_ok : preB = true := by decide +kernel
theorem endE_ok : endE = true := by decide +kernel
theorem suffixS_ok : suffix .S 0 2 = true := by decide +kernel
theorem suffixT_ok : suffix .T 2 0 = true := by decide +kernel

/-! ## Using the checks -/

theorem state_good {s : State} (h : isState s = true) : good s = true := Tree.mem_all states_ok h

attribute [irreducible] isState tri pre2

theorem cl_ge {u : Nat} (h : 4 ≤ u) : 4 ≤ cl u := by unfold cl; split <;> omega

theorem all_classes {p : Nat → Bool} (h : classes.all p = true) (u : Nat) : p (cl u) = true :=
  List.all_eq_true.mp h _ (mem_classes u)

theorem all_ctxs {p : Ctx → Bool} (h : ctxs.all p = true) (us : List Nat) : p (nb us) = true := by
  refine List.all_eq_true.mp h _ ?_
  cases us with
  | nil => simp [nb, ctxs]
  | cons u us => simp only [nb, ctxs, List.mem_cons, List.mem_map]; exact .inr ⟨_, mem_classes u, rfl⟩

theorem all_items {p : Item → Bool} (h : items.all p = true) (x : Item) : p (ab x) = true := by
  refine List.all_eq_true.mp h _ ?_
  simp only [items, List.mem_flatMap, List.mem_map]
  refine ⟨x.m, ?_, cl x.u, mem_classes _, rfl⟩
  cases x.m <;> simp

def hd : List Item → Option Item
  | [] => none
  | x :: _ => some (ab x)

theorem all_opts {p : Option Item → Bool} (h : opts.all p = true) (l : List Item) : p (hd l) = true := by
  simp only [opts, List.all_cons, Bool.and_eq_true] at h
  cases l with
  | nil => exact h.1
  | cons x l =>
    have h2 := h.2
    rw [List.all_map] at h2
    exact all_items h2 x

theorem use {a b : Bool} (h : (!a || b) = true) (ha : a = true) : b = true := by simpa [ha] using h

/-- The triples inside a list that ends with `E`. -/
def Suf : List Item → Prop
  | [] => True
  | x :: r => fol (ab x) (hd r) (hd r.tail) = true ∧ Suf r

theorem suf_good {r : List Item} : ∀ {x y : Item}, Suf (x :: y :: r) → Good (some (ab x)) (some (ab y)) r := by
  induction r with
  | nil =>
    intro x y h
    have h1 := h.1
    simp only [fol, hd, List.tail, beq_iff_eq] at h1
    exact ⟨cl y.u, by rw [← h1]; rfl⟩
  | cons z r ih => exact fun h => ⟨h.1, ih h.2⟩

theorem good_fol {a : Item} {y : Item} {r : List Item} (h : Good (some a) (some (ab y)) r) :
    fol a (some (ab y)) (hd r) = true := by
  cases r with
  | nil => obtain ⟨u, hu⟩ := h; simp only [Option.some.injEq] at hu; simp [fol, hd, hu]
  | cons z r => exact h.1

theorem good_suf : ∀ {r : List Item} {a : Option Item} {x : Item}, Good a (some (ab x)) r → Suf (x :: r)
  | [], a, x, h => by
    obtain ⟨u, hu⟩ := h; simp only [Option.some.injEq] at hu
    exact ⟨by simp [fol, hd, hu], trivial⟩
  | [y], a, x, h => by
    have h1 := good_suf h.2
    exact ⟨by have := h1.1; simpa [fol, hd] using this, h1⟩
  | y :: z :: r, a, x, h => ⟨h.2.1, good_suf h.2⟩

/-- After a stop at `X`, the first unit `y` right of it changes by `g - s`, and the list still fits. -/
theorem suf_change {M : Mark} {u g s : Nat} {y : Item} {r : List Item} (hc : suffix M (cl g) s = true) (hs : s ≤ y.u + g)
    (h : Good (some ⟨M, cl u⟩) (some (ab y)) r) (hs' : Suf r) : Suf (⟨y.m, y.u + g - s⟩ :: r) := by
  refine ⟨?_, hs'⟩
  match r, h with
  | [], ⟨v, hv⟩ => simp only [Option.some.injEq, ab, Item.mk.injEq] at hv; simp [fol, hd, ab, hv.1]
  | [a], h => obtain ⟨_, v, hv⟩ := h; simp only [Option.some.injEq] at hv; simp [fol, hd, hv]
  | a :: b :: r, h =>
    have h1 := all_items (all_classes hc u) y
    have h2 := use (all_items h1 a) h.1
    have h3 := use (all_items h2 b) h.2.1
    exact use (all_classes h3 (y.u + g - s)) (may_ok hs)

theorem g_lt (z : Z) : cl z.g = z.g := by cases z <;> rfl

theorem letter_inner {z : Z} (h : z.inner = true) (u : Nat) : letter z u = ⟨.I, u⟩ := by
  cases z <;> first | rfl | simp [Z.inner] at h

theorem min_cl (u : Nat) : min (cl u) 4 ≤ u := by unfold cl; split <;> omega

theorem pre_pair {us : List Nat} {a : Nat} (h : Pre (a :: us)) : pre2 (nb us) (cl a) = true := h.2.1

theorem back_inv : ∀ {us : List Nat} {u : Nat} {z : Z} {m : Mark} {g : Nat} {acc : List Item}, Pre us →
    isState ⟨z, m, cl g, nb us, cl u, hd acc, hd acc.tail⟩ = true →
    tri (lift (nb us.tail)) (lift (nb us)) (letter z (cl u)) = true → Suf acc → (z = .F → 4 ≤ u ∧ us ≠ []) →
    (z = .E → ∀ a r, us = a :: r → 4 ≤ a ∧ r ≠ []) → ∃ its, back z (u :: us) m g acc = some its ∧ Inv its
  | [], u, z, m, g, acc, _, hs, _, ha, hF, _ => by
    have h := state_good hs
    have hF' : ¬ (z = .F ∧ (cl u < 4 ∨ nb [] = none)) := by
      rintro ⟨rfl, _⟩; exact (hF rfl).2 rfl
    simp only [good, ite_eq_right hF'] at h
    simp only [nb] at h
    rw [back, atLeft_cl]
    cases he : atLeft z (cl u) with
    | none => simp [he] at h
    | some e =>
      rw [← atLeft_cl] at he
      have hu := (atLeft_ok he).1
      rw [atLeft_cl] at he
      cases e with
      | zero =>
        simp only [he] at h
        refine ⟨_, rfl, ?_⟩
        have h1 := use (all_classes h (u + g - 3)) (may_ok (by omega))
        simp only [Bool.and_eq_true] at h1
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
        rw [show u - 3 + g = u + g - 3 by omega]
        refine ⟨h1, h2, ?_⟩
        have hS : Suf (⟨m, u + g - 3⟩ :: acc) := ⟨h4, ha⟩
        cases acc with
        | nil =>
          simp only [fol, hd, beq_iff_eq] at h4
          exact ⟨_, by simp only [h4, ab]; rfl⟩
        | cons x r => exact ⟨h3, suf_good hS⟩
      | succ e =>
        simp only [he] at h
        refine ⟨_, rfl, ?_⟩
        have h1 := use (all_classes h (u + (e + 1) - 0)) (by
          have he3 : cl (e + 1) = e + 1 := by
            have : e + 1 ≤ 2 := by
              clear h
              unfold atLeft at he
              split at he
              · simp at he
              · split at he <;> simp at he <;> omega
            unfold cl; split <;> omega
          have := may_ok (u := u) (g := e + 1) (s := 0) (by omega)
          rwa [he3] at this)
        have h1 := use (all_classes h1 (u + (e + 1) - 0 + g - 0)) (may_ok (by omega))
        rw [show u + (e + 1) - 0 + g - 0 = u + e + 1 + g by omega] at h1
        simp only [Bool.and_eq_true] at h1
        obtain ⟨⟨h1, h3⟩, h4⟩ := h1
        refine ⟨h1, ?_⟩
        have hS : Suf (⟨m, u + e + 1 + g⟩ :: acc) := ⟨h4, ha⟩
        cases acc with
        | nil =>
          simp only [fol, hd, beq_iff_eq] at h4
          exact ⟨_, by simp only [h4, ab]; rfl⟩
        | cons x r => exact ⟨h3, suf_good hS⟩
  | v :: us, u, z, m, g, acc, hp, hs, ht, ha, hF, hE => by
    have h := state_good hs
    have hF' : ¬ (z = .F ∧ (cl u < 4 ∨ nb (v :: us) = none)) := by
      rintro ⟨rfl, h | h⟩
      · have := cl_ge (hF rfl).1; omega
      · simp [nb] at h
    simp only [good, ite_eq_right hF'] at h
    simp only [nb] at h
    have h := use (all_ctxs h us) (pre_pair hp)
    have h := use h ht
    rw [back, next_cl]
    cases hn : next z (cl u) (back2 (nb (v :: us).tail) (nb (v :: us))) with
    | none => rw [show back2 (nb us) (some (cl v)) = back2 (nb (v :: us).tail) (nb (v :: us)) from rfl, hn] at h; simp at h
    | some z' =>
      rw [show back2 (nb us) (some (cl v)) = back2 (nb (v :: us).tail) (nb (v :: us)) from rfl, hn] at h
      rw [← next_cl] at hn
      have hi := (next_ok hn).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hg, hz⟩, h⟩ := h
      have hg' : z'.g ≤ u + g := by have := min_cl u; have := min_cl g; omega
      have h := use (all_classes h (u + g - z'.g)) (may_ok hg')
      simp only [Bool.and_eq_true] at h
      simp only [ite_eq_left hg']
      refine back_inv hp.2.2 (by rw [g_lt]; exact h.2) (by rw [letter_inner hi]; exact hp.1) ⟨h.1, ha⟩ ?_ ?_
      · rintro rfl
        have : z = .E := by simpa using hz
        exact hE this v us rfl
      · rintro rfl; simp [Z.inner] at hi

/-- Used up: there are only boundaries up to the right end, and either the tape has at most two units, or the last
unit before the end one is smaller than 4. The first argument collects the units read. -/
def shortG : List Nat → List Item → Bool
  | us, ⟨.I, u⟩ :: r => shortG (u :: us) r
  | x :: us, [⟨.E, _⟩] => decide (x < 4 ∨ us = [])
  | _, _ => false

def Short (its : List Item) : Prop := shortG [] its = true

theorem go_inv : ∀ {its : List Item} {us : List Nat}, Pre us →
    Good (lift (nb us.tail)) (lift (nb us)) its → shortG us its = false → ∃ its', go us its = some its' ∧ Inv its'
  | [], us, _, ⟨u, h⟩, _ => by cases us <;> simp [nb, lift] at h
  | ⟨.I, u⟩ :: r, us, hp, h, hs => by
    have h1 : pre2 (nb us) (cl u) = true := by
      have hB := preB_ok
      simp only [preB, Bool.and_eq_true] at hB
      cases us with
      | nil => exact use (all_classes hB.1 u) h.1
      | cons a us => exact use (all_classes (use (all_classes (all_ctxs hB.2 us) a) (pre_pair hp)) u) h.1
    exact go_inv (us := u :: us) ⟨h.1, h1, hp⟩ h.2 hs
  | [⟨.S, u⟩], us, _, h, _ => by obtain ⟨_, v, hv⟩ := h; simp [ab] at hv
  | [⟨.T, u⟩], us, _, h, _ => by obtain ⟨_, v, hv⟩ := h; simp [ab] at hv
  | ⟨.E, u⟩ :: y :: r, us, _, h, _ => by
    have := all_items (all_classes (all_opts (p := fun a => classes.all fun u => items.all fun y => !tri a (some ⟨.E, u⟩) y) endE_ok
      (match us with | [] => [] | a :: _ => [⟨.I, a⟩])) u) y
    have h2 : tri (lift (nb us)) (some ⟨.E, cl u⟩) (ab y) = true := h.2.1
    cases us <;> simp_all [hd, nb, lift, ab]
  | [⟨.E, u⟩], us, hp, h, hs => by
    have h1 := use (all_classes (all_ctxs (all_ctxs stopE_ok us.tail) us) u) h.1
    rw [go]
    refine back_inv hp (g := 2) (acc := []) h1 h.1 trivial (by simp) ?_
    rintro _ a r rfl
    simpa [shortG] using hs
  | ⟨.S, u⟩ :: ⟨m, v⟩ :: r, us, hp, h, _ => by
    have hf := good_fol h.2.2
    have hS := good_suf h.2.2
    by_cases hu : u = 0
    · subst hu
      have h1 := use (all_ctxs (all_ctxs stopS0_ok us.tail) us) h.1
      have h1 := use (all_items h1 ⟨m, v⟩) h.2.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hv : 2 ≤ v := by have := h1.1; simp only [ab] at this; unfold cl at this; split at this <;> omega
      have h1 := use (all_opts h1.2 r) hf
      cases us with
      | nil => simp [nb] at h1
      | cons a us =>
        have h1 := use (all_classes h1 (v + 0 - 2)) (may_ok (u := v) (g := 0) (by omega))
        rw [go, ite_eq_right (by omega), ite_eq_left rfl]
        exact back_inv hp.2.2 (g := 1) (acc := ⟨m, v - 2⟩ :: r) h1 hp.1
          (suf_change (u := 0) (g := 0) suffixS_ok (by simpa using hv) h.2.2 hS.2) (by simp) (by simp)
    · have h1 := all_classes (all_ctxs stopS_ok us) u
      have hc : (cl u == 0) = false := by unfold cl; split <;> simp <;> omega
      rw [hc, Bool.false_or] at h1
      have h1 := use (all_items h1 ⟨m, v⟩) h.2.1
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have hv : 2 ≤ v := by have := h1.1; simp only [ab] at this; unfold cl at this; split at this <;> omega
      have h1 := use (all_opts h1.2 r) hf
      have h1 := use (all_classes h1 (v + 0 - 2)) (may_ok (u := v) (g := 0) (by omega))
      rw [go, ite_eq_right (by omega), ite_eq_right hu]
      exact back_inv hp (g := 2) (acc := ⟨m, v - 2⟩ :: r) h1 h.1
        (suf_change (u := u) (g := 0) suffixS_ok (by simpa using hv) h.2.2 hS.2) (by simp) (by simp)
  | ⟨.T, u⟩ :: ⟨m, v⟩ :: r, us, hp, h, _ => by
    have hf := good_fol h.2.2
    have hS := good_suf h.2.2
    by_cases hu : u = 1
    · subst hu
      have h1 := use (all_ctxs (all_ctxs stopT1_ok us.tail) us) h.1
      have h1 := use (all_items h1 ⟨m, v⟩) h.2.1
      have h1 := use (all_opts h1 r) hf
      cases us with
      | nil => simp [nb] at h1
      | cons a us =>
        have h1 : (if turn (back2 (nb us) (some (cl a))) = Z.P6 then _ else _) = true := h1
        have e : turn (back2 (nb us) (some (cl a))) = turn (a :: us) := turn_cl (a :: us)
        rw [go, ite_eq_left rfl]
        by_cases ht : turn (a :: us) = .P6
        · rw [ite_eq_left (e.trans ht)] at h1; rw [ite_eq_left ht]
          exact back_inv hp.2.2 (g := 3) (acc := ⟨m, v⟩ :: r) h1 hp.1 hS (by simp) (by simp)
        · rw [ite_eq_right (e ▸ ht)] at h1; rw [ite_eq_right ht]
          have h1 := use (all_classes h1 (v + 2 - 0)) (may_ok (u := v) (g := 2) (by omega))
          exact back_inv hp.2.2 (g := 1) (acc := ⟨m, v + 2⟩ :: r) h1 hp.1
            (suf_change (u := 1) (g := 2) suffixT_ok (by omega) h.2.2 hS.2) (by simp) (by simp)
    · have h1 := all_classes (all_ctxs stopT_ok us) u
      have hc : (cl u == 1) = false := by unfold cl; split <;> simp <;> omega
      rw [hc, Bool.false_or] at h1
      have h1 := use (all_items h1 ⟨m, v⟩) h.2.1
      have h1 := use (all_opts h1 r) hf
      have h1 := use (all_opts h1 r.tail) (by
        cases r with
        | nil => rfl
        | cons b r => exact hS.1)
      have h1 := use (all_classes h1 (v + 2 - 0)) (may_ok (u := v) (g := 2) (by omega))
      rw [go, ite_eq_right hu]
      exact back_inv hp (g := v + 2) (acc := r) h1 h.1 hS.2 (by simp) (by simp)

/-- **The pattern is kept.** A list with the pattern that is not used up has a next list, and that has the pattern. -/
theorem sweep_inv {its : List Item} (h : Inv its) (hs : ¬ Short its) : ∃ its', sweep its = some its' ∧ Inv its' :=
  go_inv (us := []) trivial h (by simpa [Short] using hs)

/-! ## Halting -/

def goodB : Option Item → Option Item → List Item → Bool
  | _, b, [] => (classes.any fun u => b == some ⟨.E, u⟩)
  | a, b, x :: r => tri a b (ab x) && goodB b (some (ab x)) r

theorem good_of_goodB : ∀ {its : List Item} {a b : Option Item}, goodB a b its = true → Good a b its
  | [], a, b, h => by
    simp only [goodB, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨u, _, h⟩ := h; exact ⟨u, h⟩
  | x :: r, a, b, h => by
    simp only [goodB, Bool.and_eq_true] at h
    exact ⟨h.1, good_of_goodB h.2⟩

theorem start_inv : Inv start := good_of_goodB (by decide +kernel)

theorem iter_snoc {k : Nat} : ∀ {its x : List Item}, iter k its = some x → iter (k + 1) its = sweep x := by
  induction k with
  | zero => intro its x h; cases h; simp only [iter]; cases sweep its <;> rfl
  | succ k ih =>
    intro its x h
    rw [iter] at h ⊢
    cases hs : sweep its with
    | none => simp [hs] at h
    | some y => simp only [hs, Option.bind_some] at h ⊢; exact ih h

/-- **A halt needs the long unit to be used up.** If the machine halts from blank tape, then some number of sweeps
after step 18,219 the tape is `Short`: it has only boundaries up to its right end, and either
at most two units, or a last unit before the end one that is smaller than 4. -/
theorem halt_needs_short (h : HaltsFromBlank) : ∃ k its, iter k start = some its ∧ Short its := by
  apply Classical.byContradiction
  intro hn
  refine not_halts_of_iter (fun k => ?_) h
  have : ∀ k, ∃ its, iter k start = some its ∧ Inv its := by
    intro k
    induction k with
    | zero => exact ⟨start, rfl, start_inv⟩
    | succ k ih =>
      obtain ⟨x, h1, h2⟩ := ih
      obtain ⟨y, h3, h4⟩ := sweep_inv h2 fun hs => hn ⟨k, x, h1, hs⟩
      exact ⟨y, by rw [iter_snoc h1, h3], h4⟩
  obtain ⟨its, h1, _⟩ := this k
  exact ⟨its, h1⟩

end H72026.Sweep

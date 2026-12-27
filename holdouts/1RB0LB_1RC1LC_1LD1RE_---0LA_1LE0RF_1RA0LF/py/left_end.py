#!/usr/bin/env python3
"""Write lean/LeftEnd.lean for 1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF and its sister with E0 = 1RE.

    python3 holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/left_end.py

The step counts and the cells of the rules are found by running the table (`build`) or listed in P; Lean checks all of them.
"""
import os

HOLDOUTS = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))


def table(text):
    return {("ABCDEF"[i], int(b)): w[3 * int(b):3 * int(b) + 3] for i, w in enumerate(text.split("_")) for b in "01"}


def window_run(m, left, right, q):
    """Run inside a window (left nearest first) until the head leaves it: side, steps, cells left behind, state."""
    left, right, n = list(left), list(right), 0
    while right:
        w = m[q, int(right[0])]
        n, right[0], q = n + 1, w[0], w[2]
        if w[1] == "R":
            left.insert(0, right.pop(0))
        elif left:
            right.insert(0, left.pop(0))
        else:
            return "L", n, "".join(right), q
    return "R", n, "".join(left), q


def build(tt):
    """The seven states of a trip to the right with the cells behind the head, the four of a trip to the left, one row per letter."""
    m = table(P[tt]["m"])
    RU = {"A": "111101", "F6": "11110110", "F4": "10110110", "C": "11111", "B": "1111" if tt == "L" else "1101111",
          "E": "111111", "F5": "11110"}
    LU = {"A": "0101", "B": "001011010", "D": "1100101", "D3": "110011001"}
    rows = []
    for s in sorted(RU):
        for letter, w in (("a", "01"), ("b", "10")):
            side, n, cells, q = window_run(m, RU[s][::-1], w, s[0])
            if side == "L":
                rows.append((s, letter, None, None, n))
                continue
            (c,) = [k for k, u in RU.items() if k[0] == q and cells.startswith(u[::-1])]
            rows.append((s, letter, c, cells[len(RU[c]):], n))
    return m, P[tt]["ns"], RU, LU, rows


def bl(s):
    return "[" + ", ".join("o" if c == "1" else "z" for c in s) + "]"


P={'L':dict(ns='H111009',m='1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF',kD=142,cA=28,tA=109,eA=10,A0=91,kB=36,qB='B',finB='1'*14),
   'R':dict(ns='H13552',m='1RB0LB_1RC1LC_1LD1RE_---0LA_1RE0RF_1RA0LF',kD=136,cA=22,tA=97,eA=4,A0=79,kB=30,qB='A',finB='10111111101111')}
def gen(tt):
    m,ns,RU,LU,rows=build(tt); p=P[tt]
    D3={'L':('.B','0110111'),'R':('.B','0111')}[tt]
    rb='\n'.join(f"  | .{s} => {bl(u[::-1])}" for s,u in sorted(RU.items()))
    rt='\n'.join(f"  | .{s}, .{a} => "+(f"some ({k}, .{c}, {bl(w)})" if c else 'none') for s,a,c,w,k in rows)
    return f'''import Machine

/-!
# {p['m']}: every trip of the head, and what the left end does

The head goes to and fro. Left of the head the tape is made of runs of 1s between single 0s; right of the head it is made of
the letters `a = 01` and `b = 10`. On such a tape the machine is a much smaller one:

* **Trips to the right** (`right_letter`, `right_word`): seven states, one letter at a time. The trip ends at a letter `a` met in state
  F4 or F6 (`turn_F4`, `turn_F6`). The trip to the left then starts as if the head stood in front of a run one longer than it is.
* **Trips to the left** (`left_*`): four states A, B, D, D3, one run at a time; what happens depends on the length of the run only.
  The trip ends in D at a run of 4 or more, and in D3 at a run of 1 or of 4 or more. A run of length 0, which is
  `00`, halts the machine in D and in D3 (`halt_D`, `halt_D3`).

At the left end of the tape stands the block `(10110101)^n 101101`, written `blk n`, with blank tape on its left. A trip to the left
arrives there in one of the four states, and **for every n and everything on the right** (`visit_D`, `visit_B`, `visit_D3`, `visit_A`):

* D: the block is crossed twice and is the same afterwards;
* B: the same, but the block loses its last word;
* D3: the head turns at the last word;
* A: the whole block is replaced, each word `10110101` by a rotation of `11111110`.

None of them halts (`left_end_safe`). Written by
`holdouts/1RB0LB_1RC1LC_1LD1RE_---0LA_1LE0RF_1RA0LF/py/left_end.py`; checked by the kernel.
Left tapes are written nearest cell first.
-/

namespace {ns}

open TM TM.MR

local notation "o" => true
local notation "z" => false

/-! ## Runs inside a window, for every outer tape -/

theorem exR {{n : Nat}} {{l r l' : List Bool}} {{q q' : St}} (h : lrun trans 400 0 l r q = some (.exR n l' q')) (L R : Tape) :
    steps n ⟨app l L, app r R, q⟩ = some ⟨app l' L, R, q'⟩ := lrun_sound trans 400 0 l r q _ h L R

theorem exL {{n : Nat}} {{a : Bool}} {{l r r' : List Bool}} {{q q' : St}} (h : lrun trans 400 0 l (a :: r) q = some (.exL n r' q'))
    (L R : Tape) : steps n (lcfg (app (a :: l) L) (app r R) q) = some (lcfg L (app r' R) q') :=
  lrun_sound trans 400 0 l (a :: r) q _ h L R

/-- A trip to the right that turns and leaves the window on the left. -/
theorem exR_L {{n : Nat}} {{l r r' : List Bool}} {{q q' : St}} (h : lrun trans 400 0 l r q = some (.exL n r' q')) (L R : Tape) :
    steps n ⟨app l L, app r R, q⟩ = some (lcfg L (app r' R) q') := lrun_sound trans 400 0 l r q _ h L R

/-- A trip to the left that turns inside the window. -/
theorem exT {{n : Nat}} {{a : Bool}} {{l r l' : List Bool}} {{q q' : St}} (h : lrun trans 400 0 l (a :: r) q = some (.exR n l' q'))
    (L R : Tape) : steps n (lcfg (app (a :: l) L) (app r R) q) = some ⟨app l' L, R, q'⟩ :=
  lrun_sound trans 400 0 l (a :: r) q _ h L R

theorem seq {{a b : Nat}} {{c c' d : Config}} (h₁ : steps a c = some c') (h₂ : steps b c' = some d) : steps (a + b) c = some d :=
  steps_seq trans h₁ h₂

/-! ## Trips to the right -/

/-- The letters on the right: `a = 01`, `b = 10`. -/
inductive Lt where
  | a | b
  deriving DecidableEq, Repr

def Lt.cells : Lt → List Bool
  | .a => [z, o]
  | .b => [o, z]

/-- The states of a trip to the right. -/
inductive RS where
  | A | B | C | E | F4 | F5 | F6
  deriving DecidableEq, Repr

def RS.st : RS → St
  | .A => .A | .B => .B | .C => .C | .E => .E | .F4 => .F | .F5 => .F | .F6 => .F

/-- The cells just behind the head, nearest first. -/
def RS.behind : RS → List Bool
{rb}

/-- One letter: steps, next state, cells left behind (nearest first); `none` where the trip turns. -/
def right : RS → Lt → Option (Nat × RS × List Bool)
{rt}

theorem letter {{s s' : RS}} {{x : Lt}} {{n : Nat}} {{w : List Bool}}
    (h : lrun trans 400 0 s.behind x.cells s.st = some (.exR n (s'.behind ++ w) s'.st)) (L R : Tape) :
    steps n ⟨app s.behind L, app x.cells R, s.st⟩ = some ⟨app s'.behind (app w L), R, s'.st⟩ := by
  rw [app_app]; exact exR h L R

/-- **One letter of a trip to the right**, for every tape on both sides. -/
theorem right_letter {{s s' : RS}} {{x : Lt}} {{n : Nat}} {{w : List Bool}} (h : right s x = some (n, s', w)) (L R : Tape) :
    steps n ⟨app s.behind L, app x.cells R, s.st⟩ = some ⟨app s'.behind (app w L), R, s'.st⟩ := by
  cases s <;> cases x <;> simp only [right, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> exact letter rfl L R

/-- A word of letters. -/
def rightW : RS → List Lt → Option (Nat × RS × List Bool)
  | s, [] => some (0, s, [])
  | s, x :: xs =>
    match right s x with
    | none => none
    | some (n, s₁, w) =>
      match rightW s₁ xs with
      | none => none
      | some (k, s₂, w') => some (n + k, s₂, w' ++ w)

def cells : List Lt → List Bool
  | [] => []
  | x :: xs => x.cells ++ cells xs

/-- **A trip to the right over any word of letters** on which it does not turn. -/
theorem right_word : ∀ (xs : List Lt) {{s s' : RS}} {{n : Nat}} {{w : List Bool}}, rightW s xs = some (n, s', w) → ∀ L R : Tape,
    steps n ⟨app s.behind L, app (cells xs) R, s.st⟩ = some ⟨app s'.behind (app w L), R, s'.st⟩
  | [], s, s', n, w, h, L, R => by
    simp only [rightW, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  | x :: xs, s, s', n, w, h, L, R => by
    simp only [rightW] at h
    split at h
    · cases h
    · rename_i n₁ s₁ w₁ h₁
      split at h
      · cases h
      · rename_i k s₂ w₂ h₂
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        rw [← app_app, cells, ← app_app]
        exact seq (right_letter h₁ L _) (right_word xs h₂ _ R)

/-! ## Trips to the left -/

/-- The states of a trip to the left, just after the head has read a 0. -/
inductive LS where
  | A | B | D | D3
  deriving DecidableEq, Repr

def LS.st : LS → St
  | .A => .A | .B => .B | .D => .D | .D3 => .D

/-- The cells just behind the head (on its right). -/
def LS.behind : LS → List Bool
  | .A => {bl(LU['A'])}
  | .B => {bl(LU['B'])}
  | .D => {bl(LU['D'])}
  | .D3 => {bl(LU["D3"])}

/-- The head on the first cell of `L`, on a trip to the left. -/
abbrev at_ (s : LS) (L R : Tape) : Config := lcfg L (app s.behind R) s.st

/-- Two 1s at a time, inside a run. -/
theorem pairs (j : Nat) (L R : Tape) :
    steps (j * 18) (lcfg (rep j [o, o] L) (app [z, z, o, z, o] R) .B) = some (lcfg L (app [z, z, o, z, o] (rep j [o, z] R)) .B) :=
  cross_ml trans (fun L R => exL (r' := [z, z, o, z, o, o, z]) rfl L R) j L R

/-- A, run of length `2j + 1`. -/
theorem left_A_odd (j : Nat) (L R : Tape) : steps (1 + (j * 18 + 3)) (at_ .A (app [o] (rep j [o, o] (app [z] L))) R) =
    some (at_ .A L (app [z, o] (rep j [o, z] R))) :=
  seq (exL (r' := [z, z, o, z, o]) (q' := .B) rfl _ R)
    (seq (pairs j _ R) (exL (r := [z, z, o, z, o]) (r' := [z, o, z, o, z, o]) rfl L _))

/-- A, run of length `2j + 2`. -/
theorem left_A_even (j : Nat) (L R : Tape) : steps (1 + (j * 18 + 2)) (at_ .A (app [o] (rep j [o, o] (app [o, z] L))) R) =
    some (at_ .D L (rep j [o, z] R)) :=
  seq (exL (r' := [z, z, o, z, o]) (q' := .B) rfl _ R)
    (seq (pairs j _ R) (exL (r := [z, z, o, z, o]) (r' := [o, o, z, z, o, z, o]) rfl L _))

/-- B, run of length 1. -/
theorem left_B_one (L R : Tape) : steps 2 (at_ .B (app [o, z] L) R) = some (at_ .D L (app [o, z, o, z] R)) :=
  exL (r' := [o, o, z, z, o, z, o, o, z, o, z]) rfl L R

/-- B, run of length `2j + 2`. -/
theorem left_B_even (j : Nat) (L R : Tape) : steps (18 + (j * 18 + 3)) (at_ .B (app [o, o] (rep j [o, o] (app [z] L))) R) =
    some (at_ .A L (app [z, o] (rep j [o, z] (app [o, z, o, z, o, z] R)))) :=
  seq (exL (r' := [z, z, o, z, o, o, z, o, z, o, z]) (q' := .B) rfl _ R)
    (seq (pairs j _ (app [o, z, o, z, o, z] R)) (exL (r := [z, z, o, z, o]) (r' := [z, o, z, o, z, o]) rfl L _))

/-- B, run of length `2j + 3`. -/
theorem left_B_odd (j : Nat) (L R : Tape) : steps (18 + (j * 18 + 2)) (at_ .B (app [o, o] (rep j [o, o] (app [o, z] L))) R) =
    some (at_ .D L (rep j [o, z] (app [o, z, o, z, o, z] R))) :=
  seq (exL (r' := [z, z, o, z, o, o, z, o, z, o, z]) (q' := .B) rfl _ R)
    (seq (pairs j _ (app [o, z, o, z, o, z] R)) (exL (r := [z, z, o, z, o]) (r' := [o, o, z, z, o, z, o]) rfl L _))

/-- D, run of length 1. -/
theorem left_D_one (L R : Tape) : steps 38 (at_ .D (app [o, z] L) R) = some (at_ .B L R) :=
  exL (r' := {bl('001011010')}) rfl L R

/-- D, run of length 2. -/
theorem left_D_two (L R : Tape) : steps 5 (at_ .D (app [o, o, z] L) R) = some (at_ .A L (app [o, z, z, o, z, o] R)) :=
  exL (r' := {bl('0101100101')}) rfl L R

/-- D, run of length 3. -/
theorem left_D_three (L R : Tape) : steps 4 (at_ .D (app [o, o, o, z] L) R) = some (at_ .D3 L (app [z, o] R)) :=
  exL (r' := {bl('11001100101')}) rfl L R

/-- D3, run of length 2. -/
theorem left_D3_two (L R : Tape) : steps 5 (at_ .D3 (app [o, o, z] L) R) = some (at_ .A L (app {bl('10011001')} R)) :=
  exL (r' := {bl('010110011001')}) rfl L R

/-- D3, run of length 3. -/
theorem left_D3_three (L R : Tape) : steps 4 (at_ .D3 (app [o, o, o, z] L) R) = some (at_ .D3 L (app [o, z, z, o] R)) :=
  exL (r' := {bl('1100110011001')}) rfl L R

/-! ### Where a trip to the left turns or halts -/

/-- D, run of length 4 or more: the trip turns. -/
theorem left_D_four (L R : Tape) : steps 30 (at_ .D (app [o, o, o, o] L) R) =
    some ⟨app RS.E.behind (app [z, o, o, z, o] L), R, .E⟩ :=
  exT (l' := {bl('11111101101')}) rfl L R

/-- D3, run of length 1: the trip turns. -/
theorem left_D3_one (L R : Tape) : steps 28 (at_ .D3 (app [o, z] L) R) =
    some ⟨app RS.B.behind (app {bl(D3[1])} L), R, .B⟩ :=
  exT (l' := {bl('11110110111')}) rfl L R

/-- D3, run of length 4 or more: the trip turns. -/
theorem left_D3_four (L R : Tape) : steps 36 (at_ .D3 (app [o, o, o, o] L) R) =
    some ⟨app RS.F6.behind (app [z, o, o, z, o] L), R, .F⟩ :=
  exT (l' := {bl('0110111101101')}) rfl L R

/-- `00` in state D halts the machine ... -/
theorem halt_D (L R : Tape) : step (at_ .D (app [z] L) R) = none := rfl

/-- ... and so it does in state D3. -/
theorem halt_D3 (L R : Tape) : step (at_ .D3 (app [z] L) R) = none := rfl

/-! ### Where a trip to the right turns

The trip to the left that follows is the one that starts in D or B in front of `1 L`, one step in. -/

theorem turn_F4 (L R : Tape) : steps 13 ⟨app RS.F4.behind L, app Lt.a.cells R, .F⟩ =
    steps 1 (at_ .D (app [o] L) (app [o, z] R)) :=
  (exR_L (r' := {bl('0110010110')}) rfl L R).trans (exL (r' := {bl('01100101')}) rfl L (app [o, z] R)).symm

theorem turn_F6 (L R : Tape) : steps 29 ⟨app RS.F6.behind L, app Lt.a.cells R, .F⟩ = steps 1 (at_ .B (app [o] L) R) :=
  (exR_L (r' := {bl('1001011010')}) rfl L R).trans (exL (r' := {bl('1001011010')}) rfl L R).symm

/-! ## The block at the left end -/

/-- `(10110101)^n 101101` with blank tape on its left, read from the right. -/
def blk (n : Nat) : Tape := app {bl('101101')} (rep n {bl('10101101')} blank)

theorem blk_eq (n : Nat) : blk n = rep n {bl('10110110')} (app {bl('101101')} blank) :=
  rep_rotate n {bl('101101')} {bl('10101101')} {bl('10110110')} rfl blank

/-- One more word. -/
theorem blk_succ (n : Nat) : app {bl('10110')} (blk n) = app [o, z, o] (rep (n + 1) {bl('10101101')} blank) := rfl

private theorem pad (l : List Bool) (k : Nat) : app l blank = app (l ++ List.replicate k z) blank := by
  rw [← app_app, app_zeros_blank (List.replicate k z) (by simp)]

private theorem back_l (n : Nat) (R : Tape) : ∀ L : Tape, steps (n * 50) ⟨app [o, o, o, o] L, rep n {bl('01101010')} R, .C⟩ =
    some ⟨app [o, o, o, o] (rep n {bl('10110101')} L), R, .C⟩ := fun L =>
  cross_r trans (fun L R => exR (l' := {bl('111110110101')}) rfl L R) n L R

/-- **Arrival in D: the block is crossed twice and stays as it is.** -/
theorem visit_D (n : Nat) (R : Tape) : steps (112 * n + {p['kD']}) (at_ .D (blk n) R) =
    some ⟨app RS.C.behind (app {bl('0110')} (blk n)), R, .C⟩ := by
  have h₁ := cross_ml trans (q := .D) (u := {bl('1100101')}) (w := {bl('10110110')}) (v := {bl('01101010')}) (s := 62)
    (fun L R => exL (r' := {bl('110010101101010')}) rfl L R) n (app {bl('101101')} blank) R
  have h₂ := exT (a := o) (l := {bl('01101000')}) (r := {bl('1100101')}) (l' := {bl('1111101101011010')}) (n := {p['kD']}) (q := .D) (q' := .C)
    rfl blank (rep n {bl('01101010')} R)
  have h₃ := back_l n R (app {bl('101101011010')} blank)
  have e₁ : app {bl('101101')} blank = app {bl('101101000')} blank := pad {bl('101101')} 3
  have e₂ : rep n {bl('10110101')} (app {bl('101101011010')} blank) = app {bl('10110')} (blk n) := by
    have e : app {bl('10110101101')} blank = app {bl('101101011010')} blank := pad _ 1
    rw [← e]; exact (rep_rotate n {bl('10110101101')} {bl('10101101')} {bl('10110101')} rfl blank).symm
  rw [e₂] at h₃
  rw [e₁] at h₁
  exact steps_bridge trans (seq h₁ (seq h₂ h₃)) (by omega) (by rw [blk_eq, e₁]; rfl) rfl

/-- **Arrival in B: the block is crossed twice; it loses its last word** (see `visit_B_succ`). -/
theorem visit_B (n : Nat) (R : Tape) : steps (112 * n + {p['kB']+30}) (at_ .B (blk n) R) =
    some ⟨app {bl(p['finB'])} (app [o, z, o] (rep n {bl('10101101')} blank)), R, .{p['qB']}⟩ := by
  have h₀ := exL (a := o) (l := {bl('011')}) (r := {bl('001011010')}) (r' := {bl('0011001011010')}) (n := 4) (q := .B) (q' := .B)
    rfl (app [z, o] (rep n {bl('10101101')} blank)) R
  have h₁ := cross_ml trans (q := .B) (u := {bl('001')}) (w := {bl('01101011')}) (v := {bl('01101010')}) (s := 62)
    (fun L R => exL (r' := {bl('00101101010')}) rfl L R) n (app [z, o] blank) (app {bl('1001011010')} R)
  have h₂ := exT (a := z) (l := {bl('100')}) (r := {bl('001')}) (l' := {bl('1111101')}) (n := {p['kB']}) (q := .B) (q' := .C)
    rfl blank (rep n {bl('01101010')} (app {bl('1001011010')} R))
  have h₃ := back_l n (app {bl('1001011010')} R) (app [o, z, o] blank)
  have h₄ := exR (l := [o, o, o, o]) (r := {bl('1001011010')}) (l' := {bl(p['finB'])}) (n := 26) (q := .C) (q' := .{p['qB']})
    rfl (rep n {bl('10110101')} (app [o, z, o] blank)) R
  have e₀ : app [z, o] (rep n {bl('10101101')} blank) = rep n {bl('01101011')} (app [z, o] blank) :=
    rep_rotate n [z, o] {bl('10101101')} {bl('01101011')} rfl blank
  have e₁ : app [z, o] blank = app [z, o, z, z] blank := pad [z, o] 2
  have e₂ : rep n {bl('10110101')} (app [o, z, o] blank) = app [o, z, o] (rep n {bl('10101101')} blank) :=
    (rep_rotate n [o, z, o] {bl('10101101')} {bl('10110101')} rfl blank).symm
  rw [e₂] at h₃ h₄
  rw [e₀, e₁] at h₀
  rw [e₁] at h₁
  refine steps_bridge trans (seq h₀ (seq h₁ (seq h₂ (seq h₃ h₄)))) (by omega) ?_ rfl
  rw [← e₁, ← e₀]; rfl

theorem visit_B_succ (n : Nat) (R : Tape) : steps (112 * n + {p['kB']+142}) (at_ .B (blk (n + 1)) R) =
    some ⟨app {bl(p['finB'])} (app {bl('10110')} (blk n)), R, .{p['qB']}⟩ := by
  rw [blk_succ]; exact steps_bridge trans (visit_B (n + 1) R) (by omega) rfl rfl

/-- **Arrival in D3: the head turns at the last word.** -/
theorem visit_D3 (n : Nat) (R : Tape) : steps 28 (at_ .D3 (blk n) R) =
    some ⟨app RS.B.behind (app {bl(D3[1])} (app {bl('1101')} (rep n {bl('10101101')} blank))), R, .B⟩ :=
  left_D3_one _ R

/-- **Arrival in A: the whole block is replaced.** Every word becomes a rotation of `11111110`; one of them is
spelled out at the end.
The step count and the tape are exact for every `n` and every tape `R`. -/
theorem visit_A (n : Nat) (R : Tape) : steps ({12+p['cA']} * n + {12+p['tA']+p['eA']}) (at_ .A (blk (n + 1)) R) =
    some ⟨app RS.F5.behind (rep n {bl('11101111')} (app {bl('1110110111111101')} blank)), R, .F⟩ := by
  have h₁ := cross_ml trans (q := .A) (u := []) (w := {bl('10110110')}) (v := {bl('01011001')}) (s := 12)
    (fun L R => exL (r := []) (r' := {bl('01011001')}) rfl L R) (n + 1) (app {bl('101101')} blank) (app {bl(LU['A'])} R)
  have h₂ := exT (a := o) (l := {bl('01101000')}) (r := {bl('01011001')}) (l' := {bl('11110110111111101')}) (n := {p['tA']}) (q := .A) (q' := .B)
    rfl blank (rep n {bl('01011001')} (app {bl(LU['A'])} R))
  have h₃ := cross_r trans (q := .B) (u := []) (w := {bl('01011001')}) (v := {bl('11110111')}) (s := {p['cA']})
    (fun L R => exR (l := []) (l' := {bl('11110111')}) rfl L R) n (app {bl('11110110111111101')} blank) (app {bl(LU['A'])} R)
  have h₄ := exR (l := []) (r := {bl(LU['A'])}) (l' := {bl('0111')}) (n := {p['eA']}) (q := .B) (q' := .F) rfl
    (rep n {bl('11110111')} (app {bl('11110110111111101')} blank)) R
  have e₁ : app {bl('101101')} blank = app {bl('101101000')} blank := pad {bl('101101')} 3
  have e₂ : app [o] (rep n {bl('11101111')} (app {bl('1110110111111101')} blank)) =
      rep n {bl('11110111')} (app {bl('11110110111111101')} blank) :=
    rep_rotate n [o] {bl('11101111')} {bl('11110111')} rfl _
  rw [← e₂] at h₄
  rw [← e₂] at h₃
  rw [e₁] at h₁
  exact steps_bridge trans (seq h₁ (seq h₂ (seq h₃ h₄))) (by omega) (by rw [blk_eq, e₁]; rfl) rfl

/-- The same with no whole word left. -/
theorem visit_A_zero (R : Tape) : steps {p['A0']} (at_ .A (blk 0) R) = some ⟨app RS.F6.behind (app [o, o, o, z, o] blank), R, .F⟩ := by
  have h := exT (a := o) (l := {bl('01101'+'000')}) (r := {bl(LU['A'])}) (l' := {bl('0110111111101')}) (n := {p['A0']}) (q := .A) (q' := .F)
    rfl blank R
  have e : blk 0 = app {bl('101101000')} blank := pad {bl('101101')} 3
  rw [e]; exact h

/-- **No arrival at the left end halts**, whatever the length of the block and the tape on the right: the head comes back over
the cell it came from. -/
theorem left_end_safe (s : LS) (n : Nat) (R : Tape) : ∃ k L q, steps k (at_ s (blk n) R) = some ⟨L, R, q⟩ := by
  cases s with
  | A =>
    cases n with
    | zero => exact ⟨_, _, _, visit_A_zero R⟩
    | succ n => exact ⟨_, _, _, visit_A n R⟩
  | B => exact ⟨_, _, _, visit_B n R⟩
  | D => exact ⟨_, _, _, visit_D n R⟩
  | D3 => exact ⟨_, _, _, visit_D3 n R⟩

end {ns}
'''


if __name__ == "__main__":
    for tt in P:
        with open(os.path.join(HOLDOUTS, P[tt]["m"], "lean", "LeftEnd.lean"), "w") as f:
            f.write(gen(tt))

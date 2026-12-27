import Groups

/-!
# 1RB0LE_0RC0RA_1RD1RB_0LA0RB_1LF---_1LD1LF: a fast run of the groups, with proved step counts

The first sweep of a round of the groups (`Groups.lean`) crosses all groups, so it takes at least twice as many steps as the
units of the groups are long together. `frun` runs the rounds and adds these numbers up. It keeps the groups in two parts: the
front reaches from the long unit to the last group that holds an `r`; behind it no letter changes a group, so the rest is a
queue, with the sum of its units. `runs_of_frun` turns a run into steps of the machine from blank tape.
-/

namespace H72026.Sweep

open TM

/-! ## The fast rounds -/

/-- The groups behind the front, none of which holds an `r`: `m`, then `r` in reverse order. `w` is the length of all their
units, `l` the left end. -/
structure Back where
  m : List Gr
  r : List Gr
  w : Nat
  l : LE

/-- The length of the two units of a group without an `r`. -/
def Gr.len (g : Gr) : Nat := 6 * g.b + 6 + 9 * g.d

/-- A letter that reaches the queue goes to the left end. -/
def Back.push (z : GL) (q : Back) : Option Back :=
  match lend z q.l with
  | some ([], l) => some { q with l }
  | some ([g], l) => some ⟨q.m, g :: q.r, q.w + g.len, l⟩
  | _ => none

def Back.pop : Back → Option (Gr × Back)
  | ⟨g :: m, r, w, l⟩ => some (g, ⟨m, r, w - g.len, l⟩)
  | ⟨[], r, w, l⟩ =>
    match r.reverse with
    | g :: m => some (g, ⟨m, [], w - g.len, l⟩)
    | [] => none

/-- Puts a group before the front, or into the queue if nothing behind it holds an `r`. -/
def Back.cons (g : Gr) (f : List Gr) (q : Back) : List Gr × Back :=
  if g.h = false ∧ f = [] then ([], ⟨g :: q.m, q.r, q.w + g.len, q.l⟩) else (g :: f, q)

/-- `Send` with a front and a queue; `n` bounds the depth. -/
def fsend : Nat → GL → List Gr → Back → Option (Nat × List Gr × Back)
  | 0, _, _, _ => none
  | _ + 1, .r, [], q =>
    match q.pop with
    | some (g, q) => match q.push .a with
      | some q => some (0, [⟨g.b, g.d, true⟩], q)
      | none => none
    | none => none
  | _ + 1, z, [], q => match q.push z with
    | some q => some (0, [], q)
    | none => none
  | n + 1, .a, ⟨b, d, false⟩ :: f, q => match fsend n .a f q with
    | some (c, f, q) => some (0, q.cons ⟨b, d + c, false⟩ f)
    | none => none
  | n + 1, .b, ⟨b, d, false⟩ :: f, q => match fsend n .b f q with
    | some (_, f, q) => some (0, q.cons ⟨b, d, false⟩ f)
    | none => none
  | n + 1, .r, ⟨b, d, false⟩ :: f, q => match fsend n .a f q with
    | some (c, f, q) => some (0, ⟨b, d + c, true⟩ :: f, q)
    | none => none
  | n + 1, .b, ⟨b, d, true⟩ :: f, q => match fsend n .r f q with
    | some (_, f, q) => some (0, q.cons ⟨b, d, false⟩ f)
    | none => none
  | n + 1, .a, ⟨b + 1, d, true⟩ :: f, q => match fsend n .b f q with
    | some (_, f, q) => match fsend n .r f q with
      | some (_, f, q) => some (0, q.cons ⟨b, d, false⟩ f)
      | none => none
    | none => none
  | n + 1, .a, ⟨0, d, true⟩ :: f, q =>
    if f.isEmpty && q.m.isEmpty && q.r.isEmpty then none else match fsend n .b f q with
    | some (_, f, q) => match fsend n .a f q with
      | some (c, f, q) => some (d + c, f, q)
      | none => none
    | none => none
  | _ + 1, .r, ⟨_, _, true⟩ :: _, _ => none

/-- `First` with a front and a queue. -/
def ffirst : Nat → Nat → List Gr → Back → Option (Nat × List Gr × Back)
  | 0, _, _, _ => none
  | n + 1, x, ⟨b + 1, d, true⟩ :: f, q => match fsend n .b f q with
    | some (_, f, q) => match fsend n .r f q with
      | some (_, f, q) => some (x - 1, ⟨b, d, true⟩ :: f, q)
      | none => none
    | none => none
  | n + 1, x, ⟨0, d, true⟩ :: f, q =>
    if f.isEmpty && q.m.isEmpty && q.r.isEmpty then none else match fsend n .b f q with
    | some (_, f, q) => ffirst n (x + 3 * d) f q
    | none => none
  | n + 1, x, f, q => match fsend n .r f q with
    | some (_, f, q) => some (x - 1, f, q)
    | none => none

/-- `k` rounds; `s` adds up the steps. The depth 1000 is far more than the run needs. -/
def frun : Nat → Nat → List Gr → Back → Nat → Option Nat
  | 0, _, _, _, s => some s
  | k + 1, x, f, q, s =>
    if x = 0 then none else match ffirst 1000 x f q with
    | some (x, f, q') => frun k x f q' (s + 2 * q.w)
    | none => none

def boundF (k n : Nat) : Bool :=
  match frun k groupStart.x groupStart.g ⟨[], [], 0, groupStart.l⟩ 18219 with
  | some s => decide (n ≤ s)
  | none => false

end H72026.Sweep

/-
Runnable copy of DeepMind's macro steps for 1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_---0RA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RA_1LC0LF_1RA1LD_1LB1LE_1LC0LC_HHH0RA/Proof.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepStack` (one call is one macro step); the start and the decoding are theirs too.
Nothing here is a proof. tools/outside/check_maps.py compares the decoded tapes with the machine's own run.

  lean dm_map.lean                                       print the first tapes: state left|head|right (left read outwards)
  lean -c m.c dm_map.lean && leanc -O2 -o m m.c && ./m 60    native run from the start for 60 seconds
-/
-- ---- plain-Lean stand-ins for the tape types of the cryptids library (tools/outside/prelude.lean) ----
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true
set_option maxRecDepth 100000
notation "ℕ" => Nat
/-- half a tape, nearest cell first; blank beyond the end -/
inductive ListBlank (Γ : Type) where
  | nil : ListBlank Γ
  | cons (a : Γ) (l : ListBlank Γ) : ListBlank Γ
deriving DecidableEq
instance {Γ : Type} : Inhabited (ListBlank Γ) := ⟨.nil⟩
instance {Γ : Type} [Repr Γ] : Repr (ListBlank Γ) := ⟨fun _ _ => "LB"⟩
namespace ListBlank
def head {Γ : Type} [Inhabited Γ] : ListBlank Γ → Γ | nil => default | cons a _ => a
def tail {Γ : Type} : ListBlank Γ → ListBlank Γ | nil => .nil | cons _ l => l
def append {Γ : Type} (a : List Γ) (l : ListBlank Γ) : ListBlank Γ := a.reverse.foldl (fun t x => .cons x t) l
def mk {Γ : Type} (a : List Γ) : ListBlank Γ := append a .nil
def nth {Γ : Type} [Inhabited Γ] : ListBlank Γ → Nat → Γ | nil, _ => default | cons a _, 0 => a | cons _ l, n+1 => nth l n
def toListAux {Γ : Type} : ListBlank Γ → List Γ → List Γ | nil, acc => acc | cons a l, acc => toListAux l (a :: acc)
def toList {Γ : Type} (l : ListBlank Γ) : List Γ := (toListAux l []).reverse
end ListBlank
namespace Turing
abbrev ListBlank := _root_.ListBlank
export _root_.ListBlank (cons append)
end Turing
abbrev zB := ListBlank (Fin 2)
abbrev LB := ListBlank (Fin 2)
abbrev ZTape := ListBlank (Fin 2)
structure Tape (Γ : Type) where
  head : Γ
  left : ListBlank Γ
  right : ListBlank Γ
/-- state and tape -/
structure Cfg (Γ Λ : Type) where
  q : Option Λ
  tape : Tape Γ
abbrev Cfg.headRight (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := ⟨some q, ⟨r.head, l, r.tail⟩⟩
abbrev Cfg.headLeft (q : Fin 6) (l r : ListBlank (Fin 2)) : Cfg (Fin 2) (Fin 6) := ⟨some q, ⟨l.head, l.tail, r⟩⟩
infixr:67 " >> " => ListBlank.cons
notation:67 s:67 " << " a:68 => ListBlank.cons a s
infixr:67 " +> " => ListBlank.append
notation:67 s:67 " <+ " l:68 => ListBlank.append l s
notation:65 l:66 " {{" q "}}> " r:66 => Cfg.headRight q l r
notation:65 l:66 " <{{" q "}} " r:66 => Cfg.headLeft q l r
instance {α : Type} : HPow (List α) Nat (List α) := ⟨fun w n => (List.replicate n w).flatten⟩
def init (l : List (Fin 2)) : Cfg (Fin 2) (Fin 6) := Cfg.headRight 0 .nil (ListBlank.mk l)
/-- cells put in front of an encoded half tape, or put there after dropping its first cell -/
inductive HalfTapeView (Γ : Type) where
  | id (p : List Γ)
  | tail (p : List Γ)
deriving Repr
def applyView : HalfTapeView (Fin 2) → ListBlank (Fin 2) → ListBlank (Fin 2)
  | .id p, l => ListBlank.append p l
  | .tail p, l => ListBlank.append p l.tail
/-- a configuration as `state left|head|right`, both halves nearest cell first, without blank ends -/
def cfgStr (c : Cfg (Fin 2) (Fin 6)) : String :=
  let t (l : ListBlank (Fin 2)) := (l.toList.reverse.dropWhile (· == 0)).reverse
  let f (l : ListBlank (Fin 2)) := String.join ((t l).map fun x => if x == 0 then "0" else "1")
  (match c.q with | some q => toString q.val | none => "H") ++ " " ++ f c.tape.left ++ "|" ++ (if c.tape.head == 0 then "0" else "1") ++ "|" ++ f c.tape.right
/-- cells written on both sides of the head -/
def cfgWid (c : Cfg (Fin 2) (Fin 6)) : Nat := c.tape.left.toList.length + c.tape.right.toList.length
/-- write 64 blank cells at the end of a short half tape, so that a rule that reads zeros there applies -/
def padZ (l : ListBlank (Fin 2)) : ListBlank (Fin 2) :=
  let rec short : ListBlank (Fin 2) → Nat → Bool | .nil, _ => true | .cons _ _, 0 => false | .cons _ t, n+1 => short t n
  if short l 63 then ListBlank.append (l.toList ++ List.replicate 64 0) .nil else l

/-- `List.rec` that the compiler accepts -/
def dmListRec {α : Type} {β : Type} (b : β) (f : α → List α → β → β) : List α → β
  | [] => b
  | x :: xs => f x xs (dmListRec b f xs)

instance reprFinFun {n : Nat} : Repr (Fin n → Nat) := ⟨fun f _ => repr ((List.finRange n).map f)⟩

abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
namespace SixState
abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
end SixState

structure GuardedStackSpec (Γ : Type) (Tok : Type) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ

def encGuardedHalf {Γ : Type} {Tok : Type} [Inhabited Γ]
    (spec : GuardedStackSpec Γ Tok) (xs : List (Tok × ℕ)) : ListBlank Γ :=
  dmListRec (spec.base +> default)
    (fun f _ ih => ((spec.word f.1) ^ (spec.stride f.1 * f.2 + spec.offset f.1)) +> ih) xs

structure GuardedStackState (StackMode : Type) (TokL : Type) (TokR : Type) where
  mode : StackMode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
deriving Repr

inductive StackMode
  | mA
  | mB
  | mC
  | mD
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | R1
  | R01
  | R5
  deriving DecidableEq, Repr

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, xs => (.L1, n) :: xs

def pushLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LW, d) :: rest => (.LW, d + n + 1) :: rest
  | n + 1, xs => (.LW, n) :: xs

def pushL0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | _, [] => []
  | n + 1, (.L0, 0) :: (.L1, k + 3) :: tail =>
      let body := pushLW 1 (pushL1 k tail)
      match n with
      | 0 => body
      | m + 1 => (.L0, m) :: body
  | n + 1, (.L0, d) :: rest => (.L0, d + n + 1) :: rest
  | n + 1, (.LW, d) :: rest => (.L0, n) :: (.LW, d) :: rest
  | 1, (.L1, d) :: rest => (.L0, 0) :: (.L1, d) :: rest
  | n + 2, (.L1, k + 3) :: rest =>
      let body := pushLW 1 (pushL1 k rest)
      match n with
      | 0 => body
      | m + 1 => (.L0, m) :: body
  | n + 2, (.L1, d) :: rest => (.L0, n + 1) :: (.L1, d) :: rest

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R1, d) :: rest => (.R1, d + n + 1) :: rest
  | n + 1, xs => (.R1, n) :: xs

def pushR5 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R5, d) :: rest => (.R5, d + n + 1) :: rest
  | n + 1, xs => (.R5, n) :: xs

def pushR01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.R01, d) :: rest => (.R01, d + n + 1) :: rest
  | n + 1, (.R1, k + 3) :: rest =>
      let body := pushR5 1 (pushR1 k rest)
      match n with
      | 0 => body
      | m + 1 => (.R01, m) :: body
  | n + 1, xs => (.R01, n) :: xs

def pushR011 (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushR01 1 (pushR1 1 xs)

def pushR011Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushR011 (pushR011Rep q xs)

def pushR101 (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushR1 1 (pushR01 1 xs)

def pushR101Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushR101 (pushR101Rep q xs)

def pushL10_00_rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | m + 1, xs => pushL1 10 (pushL0 2 (pushL10_00_rep m xs))

def pushR101111_rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, xs => pushR1 1 (pushR5 k (pushR01 1 (pushR1 3 xs)))

def consL1Rem (rem : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match rem with
  | 0 => rest
  | r + 1 => (.L1, r) :: rest

def decTail {Tok : Type} (t : Tok) (d : ℕ) (rest : List (Tok × ℕ)) : List (Tok × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mA =>
      match s.R with
      | [] => some ⟨.mB, pushL1 1 s.L, []⟩
      | (.R1, d) :: restN => some ⟨.mA, pushL1 (d + 1) s.L, restN⟩
      | (.R01, 0) :: restN => some ⟨.mB, pushL1 1 (pushL0 1 s.L), restN⟩
      | (.R01, d + 1) :: restN =>
          let tail := decTail .R01 d restN
          match s.L with
          | [] => some ⟨.mC, [], pushR1 5 tail⟩
          | _ :: _ => some ⟨.mC, pushL1 1 (pushL0 1 s.L), pushR1 2 tail⟩
      | (.R5, d) :: restN =>
          let k := d + 1
          let half := k / 2
          if k % 2 == 0 then
            some ⟨.mA, pushL10_00_rep half s.L, restN⟩
          else
            some ⟨.mB, pushL1 1 (pushL0 5 (pushL10_00_rep half s.L)), restN⟩
  | .mB =>
      match s.R with
      | [] => some ⟨.mC, s.L, [(.R1, 0)]⟩
      | (.R01, d) :: restN =>
          some ⟨.mC, s.L, pushR1 2 (decTail .R01 d restN)⟩
      | (.R5, d) :: restN =>
          some ⟨.mC, s.L, pushR1 6 (decTail .R5 d restN)⟩
      | (.R1, d) :: restN =>
          match s.L with
          | [] => none
          | (.L0, _) :: _ => none
          | (.LW, _) :: _ => none
          | (.L1, 0) :: restD =>
              some ⟨.mB, pushL1 1 (pushL0 (d + 1) restD), restN⟩
          | (.L1, k + 1) :: restD =>
              some ⟨.mB, pushL1 1 (pushL0 (d + 1) ((.L1, k) :: restD)), restN⟩
  | .mC =>
      match s.L with
      | [] => some ⟨.mA, [(.L1, 0)], s.R⟩
      | (.L0, d) :: restD =>
          some ⟨.mA, pushL1 1 (decTail .L0 d restD), s.R⟩
      | (.LW, d) :: restD =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d restD))), s.R⟩
      | (.L1, 0) :: restD => some ⟨.mD, restD, pushR1 1 s.R⟩
      | (.L1, 1) :: restD => some ⟨.mD, (.L1, 0) :: restD, pushR1 1 s.R⟩
      | (.L1, d + 2) :: restD =>
          let q := (d + 3) / 3
          let rem := (d + 3) % 3
          some ⟨.mC, consL1Rem rem restD, pushR011Rep q s.R⟩
  | .mD =>
      match s.L with
      | [] => some ⟨.mA, [(.L1, 0)], pushR1 2 s.R⟩
      | (.LW, d) :: restD =>
          some ⟨.mD, restD, pushR101111_rep (d + 1) s.R⟩
      | (.L1, d + 2) :: restD =>
          let q := (d + 3) / 3
          let rem := (d + 3) % 3
          some ⟨.mD, consL1Rem rem restD, pushR101Rep q s.R⟩
      | (.L1, 0) :: [] => some ⟨.mA, [(.L1, 0)], pushR1 2 s.R⟩
      | (.L1, 0) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 5 (decTail .LW d₂ rest₂), pushR1 2 s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, k₁) :: rest₃ =>
          some ⟨.mD, consL1Rem (k₁ % 3) rest₃, pushR101Rep (k₁ / 3) (pushR1 3 s.R)⟩
      | (.L1, 0) :: (.L0, 0) :: (.LW, d₃) :: rest₃ =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d₃ rest₃))), pushR1 2 s.R⟩
      | (.L1, 0) :: (.L0, e + 1) :: rest₂ =>
          some ⟨.mA, pushL1 1 (decTail .L0 e rest₂), pushR1 2 s.R⟩
      | (.L1, 0) :: _ => none
      | (.L1, 1) :: [] => some ⟨.mA, [(.L1, 0)], pushR01 1 s.R⟩
      | (.L1, 1) :: (.L0, e) :: rest₂ =>
          some ⟨.mA, pushL1 1 (decTail .L0 e rest₂), pushR01 1 s.R⟩
      | (.L1, 1) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d₂ rest₂))), pushR01 1 s.R⟩
      | (.L1, 1) :: _ => none
      | (.L0, d + 2) :: restD =>
          some ⟨.mA, pushL1 1 (decTail .L0 d restD), pushR1 2 s.R⟩
      | (.L0, 1) :: (.L1, k₁) :: rest₂ =>
          some ⟨.mD, consL1Rem (k₁ % 3) rest₂, pushR101Rep (k₁ / 3) (pushR1 3 s.R)⟩
      | (.L0, 1) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 1 (pushL0 1 (pushL1 4 (decTail .LW d₂ rest₂))), pushR1 2 s.R⟩
      | (.L0, 0) :: (.L1, 0) :: _ => none
      | (.L0, 0) :: (.L1, k₁ + 1) :: rest₂ =>
          some ⟨.mB, pushL1 1 (pushL0 1 (decTail .L1 k₁ rest₂)), pushR1 1 s.R⟩
      | (.L0, 0) :: (.LW, d₂) :: rest₂ =>
          some ⟨.mA, pushL1 5 (decTail .LW d₂ rest₂), pushR1 2 s.R⟩
      | (.L0, _) :: _ => none

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 0, 1, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R5 => [0, 1, 1, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mA => (l) {{(0 : Fin 6)}}> (r)
  | .mB => (l) {{(1 : Fin 6)}}> (r)
  | .mC => (l) <{{(2 : Fin 6)}} (r)
  | .mD => (l) <{{(3 : Fin 6)}} (r)

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mB, [(.L1, 0)], []⟩

def dmStart := s₀
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepStack s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalStackCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalStackCfg s)

-- ---- running it (tools/outside/main.lean) ----

/-- the largest number written in a text, and the digits it has; digits inside a name (`w1110`) do not count -/
def dmNum (t : String) : Nat × Nat := Id.run do
  let mut best := 0
  let mut most := 0
  let mut n := 0
  let mut digits := 0
  let mut name := false
  for c in t.toList do
    if c.isAlpha || c == '_' then name := true
    else if !c.isDigit then name := false
    if c.isDigit && !name then
      n := if digits < 18 then 10 * n + (c.toNat - 48) else n
      digits := digits + 1
    else
      if digits > most then most := digits
      if n > best then best := n
      n := 0
      digits := 0
  return (max best n, max most digits)

/-- print the tape before each of the first `n` macro steps, as long as the state's numbers stay small -/
def dmShow : Nat → type_of% dmStart → IO Unit
  | 0, _ => pure ()
  | n + 1, s => do
    if (dmNum (reprStr s)).1 > 20000 then return
    IO.println ("C " ++ dmStr s)
    match dmStep s with
    | none => IO.println "STOP"
    | some t => dmShow n t

/-- run until `lim` milliseconds after `t0`: the clock is read once per chunk of macro steps -/
partial def dmLoop (t0 lim chunk n : Nat) (s : type_of% dmStart) : IO Unit := do
  let mut s := s
  for i in [0:chunk] do
    match dmStep s with
    | none =>
      IO.println s!"STOP {n + i} {(dmNum (reprStr s)).2}"
      return
    | some t => s := t
  let now ← IO.monoMsNow
  if now - t0 > lim then
    IO.println s!"RAN {n + chunk} {(dmNum (reprStr s)).2}"
  else
    dmLoop t0 lim (if (now - t0) * 20 < lim then chunk * 2 else chunk) (n + chunk) s

/-- WIDE true: in the first 120 states the tape is at least a hundredth as wide as the state's largest number.
Then RAN macro-steps digits-of-the-largest-number, or STOP if no step applies. -/
def main (a : List String) : IO Unit := do
  let mut s := dmStart
  let mut wide := true
  for _ in [0:120] do
    let k := (dmNum (reprStr s)).1
    if k > 100000 then break
    if dmWid s * 100 < k then wide := false
    match dmStep s with
    | none => break
    | some t => s := t
  IO.println s!"WIDE {wide}"
  dmLoop (← IO.monoMsNow) (a.head!.toNat! * 1000) 1 0 dmStart

#eval dmShow 500 dmStart

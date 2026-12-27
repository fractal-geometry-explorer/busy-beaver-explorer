/-
Runnable copy of DeepMind's macro steps for 1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_---1LA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/WordRunReduction/M_1RB0RB_1RC1RA_0LD1LC_0RA1LE_1LF0LC_HHH1LA.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

The step function is DeepMind's own `stepMacro` (one call is one macro step); the start and the decoding are theirs too.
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

structure WordStackSpec (Γ : Type) (Tok : Type) (numRegs : ℕ) where
  word : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ
  base : List Γ
  regWord : Fin numRegs → List Γ

def encRegsAux {Γ : Type} [Inhabited Γ] :
    (m : ℕ) → (Fin m → List Γ) → (Fin m → ℕ) → ListBlank Γ → ListBlank Γ
  | 0, _, _, tail => tail
  | m + 1, rw, r, tail =>
      ListBlank.append ((rw 0) ^ (r 0))
        (encRegsAux m (fun i => rw i.succ) (fun i => r i.succ) tail)

def encRegs {Γ : Type} {Tok : Type} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) : ListBlank Γ :=
  encRegsAux numRegs spec.regWord regs (ListBlank.append spec.base default)

def encHalf {Γ : Type} {Tok : Type} [Inhabited Γ] {numRegs : ℕ}
    (spec : WordStackSpec Γ Tok numRegs) (regs : Fin numRegs → ℕ) :
    List (Tok × ℕ) → ListBlank Γ
  | [] => encRegs spec regs
  | (t, d) :: rest =>
      ListBlank.append ((spec.word t) ^ (spec.stride t * d + spec.offset t))
        (encHalf spec regs rest)

structure WordSysState (Mode : Type) (TokL : Type) (TokR : Type)
    (numRegsL numRegsR : ℕ) where
  mode : Mode
  regsL : Fin numRegsL → ℕ
  regsR : Fin numRegsR → ℕ
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
deriving Repr

def pushRun {Tok : Type} [DecidableEq Tok] (t : Tok) (k : ℕ) : List (Tok × ℕ) → List (Tok × ℕ)
  | [] => [(t, k)]
  | (t', d) :: rest => if t' = t then (t, d + k + 1) :: rest else (t, k) :: (t', d) :: rest

inductive WordMode where
  | AR
  | BR
  | CL
  | SweepL
  deriving DecidableEq, Repr

inductive TokL where
  | L1
  | L01
  | L6
  deriving DecidableEq, Repr

inductive TokR where
  | R1
  | R01
  | R6
  deriving DecidableEq, Repr

def specL : WordStackSpec (Fin 2) TokL 0 where
  word
    | .L1 => [1]
    | .L01 => [0, 1]
    | .L6 => [0, 1, 1, 1, 1, 1]
  stride
    | .L6 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

def specR : WordStackSpec (Fin 2) TokR 0 where
  word
    | .R1 => [1]
    | .R01 => [0, 1]
    | .R6 => [1, 0, 1, 0, 1, 1]
  stride
    | .R6 => 1
    | _ => 0
  offset := fun _ => 1
  base := []
  regWord := Fin.elim0

abbrev Sys := WordSysState WordMode TokL TokR 0 0

abbrev mkSys (m : WordMode) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) : Sys :=
  ⟨m, Fin.elim0, Fin.elim0, L, R⟩

def qMode : WordMode → Fin 6
  | .AR => 0
  | .BR => 1
  | .CL => 2
  | .SweepL => 2

def vL : WordMode → HalfTapeView (Fin 2)
  | .AR => .id [1]
  | _ => .id []

def vR : WordMode → HalfTapeView (Fin 2)
  | .SweepL => .id [1, 1]
  | _ => .id []

def evalCfg (s : Sys) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .AR => (applyView (vL .AR) (encHalf specL s.regsL s.L)) {{qMode .AR}}>
      (applyView (vR .AR) (encHalf specR s.regsR s.R))
  | .BR => (applyView (vL .BR) (encHalf specL s.regsL s.L)) {{qMode .BR}}>
      (applyView (vR .BR) (encHalf specR s.regsR s.R))
  | m => (applyView (vL m) (encHalf specL s.regsL s.L)) <{{qMode m}}
      (applyView (vR m) (encHalf specR s.regsR s.R))

abbrev pushL6 (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushRun .L6 n L

abbrev pushR6 (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushRun .R6 n R

def peelL6 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L6, d) :: rest

def peelR6 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.R6, d) :: rest

def prependZeroR : List (TokR × ℕ) → Option (List (TokR × ℕ))
  | (.R1, _) :: rr => some ((.R01, 0) :: rr)
  | (.R6, d) :: rr =>
      some ((.R01, 0) :: (.R01, 0) :: (.R01, 0) :: (.R1, 0) :: peelR6 d rr)
  | _ => none

def stepEL (L : List (TokL × ℕ)) (R₀ : List (TokR × ℕ)) : Option Sys :=
  match L with
  | [] => none
  | (.L1, _) :: lr => some (mkSys .CL lr ((.R01, 0) :: R₀))
  | (.L01, _) :: lr =>
      let rr := (.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀
      match lr with
      | [] => some (mkSys .BR [(.L1, 0)] rr)
      | (.L1, _) :: [] => some (mkSys .BR [] rr)
      | (.L1, _) :: (.L1, _) :: lr₃ => some (mkSys .BR ((.L01, 0) :: lr₃) rr)
      | (.L1, _) :: _ => none
      | (.L01, _) :: lr₂ => some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: lr₂) rr)
      | (.L6, d₂) :: lr₂ =>
          some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: (.L1, 0) ::
            (.L1, 0) :: (.L1, 0) :: peelL6 d₂ lr₂) rr)
  | (.L6, d) :: lr =>
      some (mkSys .BR ((.L01, 0) :: (.L1, 0) :: (.L1, 0) :: peelL6 d lr)
        ((.R1, 0) :: (.R1, 0) :: (.R1, 0) :: R₀))

def stepMacro (s : Sys) : Option Sys :=
  match s.mode with
  | .AR =>
      match s.R with
      | [] => some (mkSys .BR ((.L1, 0) :: (.L1, 0) :: s.L) [])
      | (.R1, _) :: rr => some (mkSys .BR ((.L01, 0) :: s.L) rr)
      | (.R01, _) :: rr => some (mkSys .AR ((.L1, 0) :: (.L1, 0) :: s.L) rr)
      | (.R6, d) :: rr =>
          some (mkSys .CL ((.L1, 0) :: (.L01, 0) :: s.L)
            ((.R1, 0) :: (.R01, 0) :: (.R1, 0) :: peelR6 d rr))
  | .BR =>
      match s.R with
      | [] => stepEL s.L []
      | (.R1, _) :: rr => some (mkSys .AR s.L rr)
      | (.R01, _) :: rr => some (mkSys .CL ((.L1, 0) :: s.L) ((.R1, 0) :: rr))
      | (.R6, d) :: rr => some (mkSys .BR (pushL6 d s.L) rr)
  | .CL =>
      match s.L with
      | [] => some (mkSys .BR [(.L1, 0)] s.R)
      | (.L1, _) :: lr =>
          match s.R with
          | (.R1, _) :: rr => some (mkSys .SweepL lr rr)
          | _ => some (mkSys .CL lr ((.R1, 0) :: s.R))
      | (.L01, _) :: lr =>
          match prependZeroR s.R with
          | some p => stepEL lr p
          | none => none
      | (.L6, d) :: lr =>
          match prependZeroR s.R with
          | some p =>
              some (mkSys .CL ((.L1, 0) :: (.L1, 0) :: (.L1, 0) :: peelL6 d lr) ((.R01, 0) :: p))
          | none => none
  | .SweepL =>
      match s.L with
      | [] => some (mkSys .BR [(.L1, 0)] ((.R1, 0) :: (.R1, 0) :: s.R))
      | (.L1, _) :: lr => some (mkSys .SweepL lr ((.R1, 0) :: s.R))
      | (.L01, _) :: lr =>
          match lr with
          | (.L1, _) :: (.L1, _) :: lr₂ => some (mkSys .CL lr₂ (pushR6 0 s.R))
          | _ => stepEL lr ((.R01, 0) :: (.R1, 0) :: s.R)
      | (.L6, d) :: lr => some (mkSys .SweepL lr (pushR6 d s.R))

def s₀ : Sys := mkSys .BR [(.L1, 0)] []

def dmStart := s₀
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepMacro s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalCfg s)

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

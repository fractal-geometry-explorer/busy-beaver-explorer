/-
Runnable copy of DeepMind's macro steps for 1RB0LB_0LC0RD_1LA1LB_0RE---_0RF1RD_1RB1RE.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE/SolutionPart0.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0LB_0LC0RD_1LA1LB_0REHHH_0RF1RD_1RB1RE/Proof.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

DeepMind's file proves its rules one theorem at a time and has no step function. Each `dmR` below is one of those
theorems read as a rewriting rule; the first that applies is used. Rules that could not be turned into code are left out.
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

inductive Mode192 where
  | mB
  | mD
  | mE
  deriving DecidableEq, Repr

structure HState192 where
  mode : Mode192
  hd : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

def popB : List Bool → Bool × List Bool
  | [] => (false, [])
  | b :: bs => (b, bs)

def toBit : Bool → Fin 2
  | false => 0
  | true => 1

def pushBits : List Bool → ListBlank (Fin 2) → ListBlank (Fin 2)
  | [], t => t
  | b :: bs, t => ListBlank.cons (toBit b) (pushBits bs t)

def encodeBits (bs : List Bool) : ListBlank (Fin 2) :=
  pushBits bs default

def modeToState : Mode192 → Fin 6
  | .mB => 1
  | .mD => 3
  | .mE => 4

def enc192 (s : HState192) : Cfg (Fin 2) (Fin 6) :=
  ⟨some (modeToState s.mode), ⟨toBit s.hd, encodeBits s.l, encodeBits s.r⟩⟩

def stepAtomic (s : HState192) : Option (HState192 × ℕ) :=
  match s.mode with
  | .mB =>
    match s.hd with
    | false =>
      let (b1, l1) := popB s.l
      if b1 then
        let (c, l2) := popB l1
        some (⟨.mB, c, l2, true :: false :: s.r⟩, 2)
      else
        let (b2, l2) := popB l1
        if !b2 then
          some (⟨.mB, true, true :: l2, false :: s.r⟩, 3)
        else
          let (c, l3) := popB l2
          some (⟨.mB, c, l3, false :: true :: false :: s.r⟩, 3)
    | true =>
      let (c, r1) := popB s.r
      some (⟨.mD, c, false :: s.l, r1⟩, 1)
  | .mD =>
    match s.hd with
    | true => none
    | false =>
      let (c, r1) := popB s.r
      some (⟨.mE, c, false :: s.l, r1⟩, 1)
  | .mE =>
    match s.hd with
    | true =>
      let (c, r1) := popB s.r
      some (⟨.mD, c, true :: s.l, r1⟩, 1)
    | false =>
      let (b1, r1) := popB s.r
      let (c, r2) := popB r1
      if !b1 then
        some (⟨.mB, c, true :: false :: s.l, r2⟩, 2)
      else
        some (⟨.mE, c, true :: false :: s.l, r2⟩, 2)

def isInterior (s : HState192) : Bool :=
  match s.mode, s.hd with
  | .mB, false =>
    match s.l with
    | true :: _ :: _ => true
    | false :: false :: _ => true
    | false :: true :: _ :: _ => true
    | _ => false
  | .mB, true => !s.r.isEmpty
  | .mD, false => !s.r.isEmpty
  | .mD, true => false
  | .mE, false =>
    match s.r with
    | _ :: _ :: _ => true
    | _ => false
  | .mE, true => !s.r.isEmpty

def mkML (r : List Bool) : HState192 := ⟨.mD, false, [false, true], r⟩

def mkMR (l : List Bool) : HState192 := ⟨.mB, false, l, []⟩

def s0_192 : HState192 := mkMR [true, false, false, true, false, false, true]

inductive SegMode where
  | mL
  | mR
  deriving DecidableEq, Repr

abbrev SegState := SegMode × List Bool

def toHState : SegState → HState192
  | (.mL, r) => mkML r
  | (.mR, l) => mkMR l

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  enc192 (toHState s)

inductive DMSt where
  | enc192 (a0 : HState192)
  | evalCfg (a0 : SegState)
deriving Repr

-- R:stepAtomic_reachesPlus
def dmR0 : DMSt → Option (Option DMSt)
  | .enc192 s => match stepAtomic s with | some (s', dt) => (some (some (.enc192 s'))) | none => none
  | _ => none

-- R:boundary_to_ext
def dmR1 : DMSt → Option (Option DMSt)
  | .enc192 s => if isInterior s = false then (some none) else none
  | _ => none

-- R:segmented_step_sound
def dmR2 : DMSt → Option (Option DMSt)
  | .evalCfg s => some none
  | _ => none

def dmPad : DMSt → DMSt
  | .enc192 a0 => .enc192 a0
  | .evalCfg a0 => .evalCfg a0

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s

def dmStart : DMSt := .enc192 s0_192

def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .enc192 a0 => enc192 a0
  | .evalCfg a0 => evalCfg a0

def dmStr (s : DMSt) : String := cfgStr (dmCfg s)
def dmWid (s : DMSt) : Nat := cfgWid (dmCfg s)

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

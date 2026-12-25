/-
Runnable copy of DeepMind's macro steps for 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/SolutionPart0.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/SolutionPart1.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/SolutionPart2.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1RA_1LC0RB_1LD0LB_1RA0LE_HHH1LF_1LB0LA/Proof.lean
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

inductive SegRegionKind (Γ : Type) where
  | reg (blk : List Γ) (val : ℕ)
  | wordRun (frames : List (List Γ × ℕ))
  | finWord (words : List (List Γ))
  | gadget (w : List Γ)
deriving Repr

def evalSegRegion {Γ : Type} : SegRegionKind Γ → List Γ
  | .reg blk v => blk ^ v
  | .wordRun [] => []
  | .wordRun ((w, m) :: rest) => (w ^ m) ++ evalSegRegion (.wordRun rest)
  | .finWord [] => []
  | .finWord (w :: ws) => w ++ evalSegRegion (.finWord ws)
  | .gadget w => w

def evalSegmentedHalf {Γ : Type} [Inhabited Γ] : List (SegRegionKind Γ) → ListBlank Γ
  | [] => default
  | reg :: rest => ListBlank.append (evalSegRegion reg) (evalSegmentedHalf rest)

def cfgHubC0 (l : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some 2, ⟨0, l, (1 : Fin 2) >> (1 : Fin 2) >> default⟩⟩

inductive SegMode where
  | even
  | odd
  deriving DecidableEq, Repr

abbrev SegState := SegMode × ℕ × List (Fin 2)

def bitsToFrames : List (Fin 2) → List (List (Fin 2) × ℕ)
  | [] => []
  | b :: bs => ([b], 1) :: bitsToFrames bs

def segsL (s : SegState) : List (SegRegionKind (Fin 2)) :=
  match s.1 with
  | .even => [.reg [1, 1] s.2.1, .wordRun (bitsToFrames s.2.2)]
  | .odd => [.gadget [1], .reg [1, 1] s.2.1, .wordRun (bitsToFrames s.2.2)]

def evalCfg (s : SegState) : Cfg (Fin 2) (Fin 6) :=
  cfgHubC0 (evalSegmentedHalf (segsL s))

inductive InitTok : Type
  | b0 | b1
  deriving DecidableEq, Repr

def initTokWord : InitTok → List (Fin 2)
  | .b0 => [0]
  | .b1 => [1]

inductive InitSide : Type
  | nil : InitSide
  | cons : InitTok → ℕ → InitSide → InitSide
  deriving DecidableEq, Repr

abbrev InitRaw : Type := Bool × InitSide × InitSide

def initBitOf : Bool → Fin 2
  | false => 0
  | true => 1

def encInitSide : InitSide → zB
  | .nil => default
  | .cons t k rest => ((initTokWord t) ^ (k + 1)) +> encInitSide rest

def mkInitCfg (q : Fin 6) (h : Fin 2) (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, l, r⟩⟩

def encInitRaw (s : InitRaw) : Cfg (Fin 2) (Fin 6) :=
  mkInitCfg 2 (initBitOf s.1) (encInitSide s.2.1) (encInitSide s.2.2)

def initPushB0 (k : ℕ) : InitSide → InitSide
  | .nil => .nil
  | .cons .b0 k0 rest => .cons .b0 (k + 1 + k0) rest
  | s => .cons .b0 k s

def initPushB1 (k : ℕ) : InitSide → InitSide
  | .nil => .cons .b1 k .nil
  | .cons .b1 k0 rest => .cons .b1 (k + 1 + k0) rest
  | s => .cons .b1 k s

def initPopSide : InitSide → Bool × InitSide
  | .nil => (false, .nil)
  | .cons .b0 0 rest => (false, rest)
  | .cons .b0 (k + 1) rest => (false, .cons .b0 k rest)
  | .cons .b1 0 rest => (true, rest)
  | .cons .b1 (k + 1) rest => (true, .cons .b1 k rest)

def initStripA (l : InitSide) : InitSide → ℕ × InitSide × InitSide
  | .cons .b1 k rest =>
    let sub := initStripA (initPushB1 k l) rest
    (k + 1 + sub.1, sub.2.1, sub.2.2)
  | .nil => (0, l, .nil)
  | .cons .b0 0 rest => (0, l, rest)
  | .cons .b0 (k + 1) rest => (0, l, .cons .b0 k rest)

def initStripB (l : InitSide) : InitSide → ℕ × InitSide × InitSide
  | .cons .b1 k rest =>
    let sub := initStripB (initPushB0 k l) rest
    (k + 1 + sub.1, sub.2.1, sub.2.2)
  | .nil => (0, l, .nil)
  | .cons .b0 0 rest => (0, l, rest)
  | .cons .b0 (k + 1) rest => (0, l, .cons .b0 k rest)

def splitInitL (l r : InitSide) : InitSide × InitSide :=
  match l with
  | .cons .b1 (m0 + 3) rest =>
    let q := m0 / 2 + 1
    let rem := m0 % 2
    (InitSide.cons .b1 (1 + rem) rest, initPushB1 (2 * q - 1) r)
  | _ => (l, r)

def stepInitCHub (h : Bool) (l r : InitSide) : Option InitRaw :=
  if h then
    let p1 := initPopSide l
    if p1.1 then
      some (false, p1.2, initPushB1 0 r)
    else
      let p2 := initPopSide p1.2
      some (p2.1, p2.2, initPushB1 0 (initPushB0 0 r))
  else
    let (l0, r0) := splitInitL l r
    let p1 := initPopSide l0
    if !p1.1 then
      let sA := initStripA (initPushB1 1 p1.2) r0
      let sB := initStripB (initPushB1 0 sA.2.1) sA.2.2
      let ph := initPopSide sB.2.1
      some (ph.1, ph.2, initPushB1 0 sB.2.2)
    else
      let p2 := initPopSide p1.2
      if !p2.1 then
        none
      else
        let p3 := initPopSide p2.2
        let p4 := initPopSide p3.2
        if !p3.1 then
          if !p4.1 then
            let p5 := initPopSide p4.2
            some (p5.1, p5.2, initPushB1 2 (initPushB0 0 (initPushB1 0 r0)))
          else
            some (false, initPushB0 1 p4.2, initPushB1 1 r0)
        else if !p4.1 then
          some (true, p4.2, initPushB1 1 (initPushB0 0 (initPushB1 0 r0)))
        else
          some (false, initPushB1 1 p4.2, initPushB1 1 r0)

def stepInit (s : InitRaw) : Option InitRaw :=
  match s with
  | (false, .cons .b1 a0 (.cons .b0 b0 rest), .cons .b1 rk .nil) =>
    if rk == 1 && decide (4 ≤ a0) && a0 % 2 == 0 && decide (4 ≤ b0) then
      let a := a0 + 1
      let b := b0 + 1
      let k := (b - 1) / 4
      let brem := b - 4 * k
      some (false, .cons .b1 (a + 6 * k - 1) (.cons .b0 (brem - 1) rest), .cons .b1 1 .nil)
    else
      stepInitCHub false (.cons .b1 a0 (.cons .b0 b0 rest)) (.cons .b1 rk .nil)
  | (h, l, r) => stepInitCHub h l r

def mkCfgB (q : Fin 6) (h : Fin 2) (l r : zB) : Cfg (Fin 2) (Fin 6) :=
  ⟨some q, ⟨h, l, r⟩⟩

inductive DMSt where
  | cfgHubC0 (a0 : zB)
  | encInitRaw (a0 : InitRaw)
  | evalCfg (a0 : SegState)
  | mkCfgB (a0 : Fin 6) (a1 : Fin 2) (a2 : zB) (a3 : zB)
deriving Repr

-- R:stepInitCHub_sound
def dmR0 : DMSt → Option (Option DMSt)
  | .encInitRaw (h, l, r) => match stepInitCHub h l r with | some s' => (some (some (.encInitRaw s'))) | none => none
  | _ => none

-- R:stepInit_sound
def dmR1 : DMSt → Option (Option DMSt)
  | .encInitRaw s => match stepInit s with | some s' => (some (some (.encInitRaw s'))) | none => none
  | _ => none

-- R:wb_bounce_A_end
def dmR2 : DMSt → Option (Option DMSt)
  | .mkCfgB 0 1 L default => some (some (.cfgHubC0 L))
  | _ => none

-- R:segmented_step_sound_tm
def dmR3 : DMSt → Option (Option DMSt)
  | .evalCfg s => some none
  | _ => none

-- R:segmented_step_sound
def dmR4 : DMSt → Option (Option DMSt)
  | .evalCfg s => some none
  | _ => none

def dmPad : DMSt → DMSt
  | .cfgHubC0 a0 => .cfgHubC0 (padZ a0)
  | .encInitRaw a0 => .encInitRaw a0
  | .evalCfg a0 => .evalCfg a0
  | .mkCfgB a0 a1 a2 a3 => .mkCfgB a0 a1 (padZ a2) (padZ a3)

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s

def dmStart : DMSt := .encInitRaw (true, .nil, .cons .b1 0 .nil)

def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .cfgHubC0 a0 => cfgHubC0 a0
  | .encInitRaw a0 => encInitRaw a0
  | .evalCfg a0 => evalCfg a0
  | .mkCfgB a0 a1 a2 a3 => mkCfgB a0 a1 a2 a3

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

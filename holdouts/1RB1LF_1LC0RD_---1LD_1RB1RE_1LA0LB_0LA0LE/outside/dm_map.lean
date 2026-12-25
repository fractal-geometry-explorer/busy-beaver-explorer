/-
Runnable copy of DeepMind's macro steps for 1RB1LF_1LC0RD_---1LD_1RB1RE_1LA0LB_0LA0LE.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LF_1LC0RD_HHH1LD_1RB1RE_1LA0LB_0LA0LE/PriorGuarded.lean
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

structure CounterRecordSpec (Γ : Type) (Tok : Type) where
  delim : Tok → List Γ
  body : Tok → List Γ
  sfx : Tok → List Γ
  stride : Tok → ℕ
  offset : Tok → ℕ

def evalCounterRecord {Γ : Type} {Tok : Type}
    (spec : CounterRecordSpec Γ Tok) (r : Tok × ℕ) : List Γ :=
  spec.delim r.1 ++ ((spec.body r.1) ^ (spec.stride r.1 * r.2 + spec.offset r.1)) ++ spec.sfx r.1

def encCounterHalf {Γ : Type} {Tok : Type} [Inhabited Γ]
    (spec : CounterRecordSpec Γ Tok) : List (Tok × ℕ) → ListBlank Γ
  | [] => default
  | r :: rs => (evalCounterRecord spec r) +> encCounterHalf spec rs

structure GLCState (Mode : Type) (TokL : Type) (TokR : Type) where
  mode : Mode
  L : List (TokL × ℕ)
  R : List (TokR × ℕ)
  deriving DecidableEq, Repr

structure GuardedListCounterSys (Γ : Type) (Mode : Type)
    (TokL : Type) (TokR : Type) where
  specL : CounterRecordSpec Γ TokL
  specR : CounterRecordSpec Γ TokR
  validState : GLCState Mode TokL TokR → Bool
  stepMacro : GLCState Mode TokL TokR → Option (GLCState Mode TokL TokR)
  start : GLCState Mode TokL TokR

inductive ListCounterMode
  | mBR
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | RO
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body := fun _ => [1]
  sfx := fun _ => [0]
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L0, _) :: (.L1, d₂) :: rest => validL ((.L1, d₂) :: rest)
  | (.L1, _) :: (.L0, d₂) :: rest => validL ((.L0, d₂) :: rest)
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L

def pushL1 (n : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, n)]
  | (.L1, a) :: rest => (.L1, a + n + 1) :: rest
  | (.L0, z) :: rest => (.L1, n) :: (.L0, z) :: rest

def pushL0 (n : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, z) :: rest => (.L0, z + n + 1) :: rest
  | (.L1, a) :: rest => (.L0, n) :: (.L1, a) :: rest

def pushL100s : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | q + 1, L => pushL1 0 (pushL0 1 (pushL100s q L))

def bumpR (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.RO, k)]
  | (.RO, d) :: rest => (.RO, d + k + 1) :: rest

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mBR =>
      match s.R with
      | (.RO, d) :: restR =>
          let q := d / 3
          let L_mid := pushL100s q s.L
          match d % 3 with
          | 0 => some ⟨.mBR, pushL1 0 (pushL0 0 L_mid), restR⟩
          | 1 => some ⟨.mFL, pushL0 0 L_mid, bumpR 1 restR⟩
          | _ => some ⟨.mBR, pushL1 0 (pushL0 0 L_mid), bumpR 1 restR⟩
      | [] =>
          match s.L with
          | [] => none
          | (.L0, _) :: _ => none
          | (.L1, 0) :: [] => some ⟨.mBR, [(.L1, 0)], [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 0) :: rest2 =>
              some ⟨.mFL, pushL0 0 (pushL1 0 rest2), [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 1) :: rest2 =>
              some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest2, [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 2) :: rest2 =>
              some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest2, [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, 3) :: rest2 =>
              some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 2) :: rest2, [(.RO, 1)]⟩
          | (.L1, 0) :: (.L0, z + 4) :: rest2 =>
              some ⟨.mBR, (.L1, 0) :: (.L0, 1) :: (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, z) :: rest2, [(.RO, 0)]⟩
          | (.L1, 0) :: (.L1, _) :: _ => none 
          | (.L1, 1) :: [] => some ⟨.mBR, [(.L1, 0), (.L0, 0), (.L1, 0)], []⟩
          | (.L1, 1) :: rest => some ⟨.mBR, pushL1 0 (pushL0 0 rest), [(.RO, 0)]⟩
          | (.L1, a + 2) :: rest =>
              some ⟨.mBR, (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: (.L1, a) :: rest, []⟩
  | .mFL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], bumpR 1 s.R⟩
      | (.L0, 0) :: (.L1, 0) :: rest2 => some ⟨.mFL, rest2, (.RO, 0) :: s.R⟩
      | (.L0, 0) :: (.L1, 1) :: rest2 => some ⟨.mFL, (.L1, 0) :: rest2, (.RO, 0) :: s.R⟩
      | (.L0, 0) :: (.L1, 2) :: rest2 => some ⟨.mFL, (.L1, 1) :: rest2, (.RO, 0) :: s.R⟩
      | (.L0, 0) :: (.L1, a + 3) :: rest2 =>
          some ⟨.mBR, (.L1, a) :: rest2, (.RO, 2) :: s.R⟩
      | (.L0, 0) :: _ => some ⟨.mFL, [], (.RO, 0) :: s.R⟩ 
      | (.L0, 1) :: (.L1, 0) :: rest2 => some ⟨.mBR, pushL1 0 (pushL0 0 rest2), bumpR 0 s.R⟩
      | (.L0, 1) :: (.L1, a + 1) :: rest2 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, 0) :: (.L1, a) :: rest2, bumpR 0 s.R⟩
      | (.L0, 1) :: _ => some ⟨.mBR, [(.L1, 0)], bumpR 0 s.R⟩ 
      | (.L0, 2) :: rest => some ⟨.mBR, pushL1 0 rest, bumpR 1 s.R⟩
      | (.L0, z + 3) :: rest => some ⟨.mBR, (.L1, 0) :: (.L0, z) :: rest, bumpR 1 s.R⟩
      | (.L1, 0) :: [] => some ⟨.mBR, [(.L1, 0)], (.RO, 0) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, 0) :: rest3 => some ⟨.mFL, rest3, (.RO, 1) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, 1) :: rest3 => some ⟨.mFL, (.L1, 0) :: rest3, (.RO, 1) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, 2) :: rest3 => some ⟨.mFL, (.L1, 1) :: rest3, (.RO, 1) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: (.L1, a + 3) :: rest3 =>
          some ⟨.mBR, (.L1, a) :: rest3, (.RO, 3) :: s.R⟩
      | (.L1, 0) :: (.L0, 0) :: _ => some ⟨.mFL, [], (.RO, 1) :: s.R⟩ 
      | (.L1, 0) :: (.L0, 1) :: rest2 => some ⟨.mBR, pushL1 0 rest2, (.RO, 0) :: s.R⟩
      | (.L1, 0) :: (.L0, z + 2) :: rest2 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, z) :: rest2, (.RO, 0) :: s.R⟩
      | (.L1, 0) :: (.L1, _) :: _ => some ⟨.mBR, [(.L1, 0)], (.RO, 0) :: s.R⟩ 
      | (.L1, 1) :: [] => none
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: [] =>
          some ⟨.mFL, [(.L0, 0), (.L1, 0)], (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest4 =>
          some ⟨.mFL, pushL0 0 (pushL1 0 rest4), (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest4 =>
          some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 0) :: rest4, (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 2) :: rest4 =>
          some ⟨.mFL, (.L0, 0) :: (.L1, 0) :: (.L0, 1) :: rest4, (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, 3) :: rest4 =>
          some ⟨.mBR, pushL1 0 rest4, (.RO, 2) :: (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L0, z + 4) :: rest4 =>
          some ⟨.mBR, (.L1, 0) :: (.L0, z) :: rest4, (.RO, 2) :: (.RO, 1) :: s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, 0) :: (.L1, _) :: _ => none 
      | (.L1, 1) :: (.L0, 0) :: (.L1, 1) :: rest3 =>
          some ⟨.mBR, pushL1 1 (pushL0 0 rest3), bumpR 1 s.R⟩
      | (.L1, 1) :: (.L0, 0) :: (.L1, a + 2) :: rest3 =>
          some ⟨.mBR, (.L1, 1) :: (.L0, 0) :: (.L1, a) :: rest3, bumpR 1 s.R⟩
      | (.L1, 1) :: (.L0, 0) :: _ => none 
      | (.L1, 1) :: (.L0, _ + 1) :: _ => none
      | (.L1, 1) :: (.L1, _) :: _ => none 
      | (.L1, a + 2) :: rest => some ⟨.mBR, (.L1, a) :: rest, bumpR 1 s.R⟩

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mBR => (encCounterHalf specL s.L) {{1}}> (encCounterHalf specR s.R)
  | .mFL => (encCounterHalf specL s.L) <{{5}} (encCounterHalf specR s.R)

def dmStart := sys.start
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepMacro s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalListCounterCfg s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalListCounterCfg s)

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

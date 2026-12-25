/-
Runnable copy of DeepMind's macro steps for 1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RD---_0RC0LA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0LF_1RD0LB_0RA1RE_1RDHHH_0RC0LA/PriorGuarded.lean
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
  | mAR
  | mER
  | mDL
  deriving DecidableEq, Repr

inductive TokL
  | L01
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L01 => [0, 1]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R01 => [0, 1]
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [_] => true
  | (.L01, _) :: (.L01, _) :: _ => false
  | (.L1, _) :: (.L1, _) :: _ => false
  | _ :: r₂ :: rest => validL (r₂ :: rest)

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R01, _)] => true
  | [(.R1, _)] => true
  | [(.R0, _)] => false
  | (.R01, _) :: (.R01, _) :: _ => false
  | (.R01, _) :: r₂ :: rest => validR (r₂ :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: r₂ :: rest => validR (r₂ :: rest)
  | (.R0, _) :: (.R01, d₂) :: rest => validR ((.R01, d₂) :: rest)
  | (.R0, _) :: _ => false

def headNotR1 : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => false
  | _ => true

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R &&
    match s.mode with
    | .mDL => headNotR1 s.R
    | .mAR => true
    | .mER => true

def pushL1 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L1, k)]
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | f :: rest => (.L1, k) :: f :: rest

def pushL01 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L01, k)]
  | (.L01, d) :: rest => (.L01, d + k + 1) :: rest
  | f :: rest => (.L01, k) :: f :: rest

def pushR01 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R01, k)]
  | (.R01, d) :: rest => (.R01, d + k + 1) :: rest
  | f :: rest => (.R01, k) :: f :: rest

def pushR1 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, k)]
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | f :: rest => (.R1, k) :: f :: rest

def pushR0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R01, d) :: rest => (.R0, 0) :: (.R01, d) :: rest
  | (.R1, 0) :: rest => pushR01 0 rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest

def bounceR0 (L : List (TokL × ℕ)) (z d₂ : ℕ) (Rs₂ : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  match z with
  | 0 => ⟨.mDL, pushL1 0 L,
      match d₂ with
      | 0 => pushR01 0 (pushR0 Rs₂)
      | d₂' + 1 => (.R01, 0) :: (.R0, 0) :: (.R01, d₂') :: Rs₂⟩
  | 1 => ⟨.mDL, pushL01 0 L,
      match d₂ with
      | 0 => (.R01, 0) :: pushR1 0 Rs₂
      | d₂' + 1 => (.R01, 0) :: (.R1, 0) :: (.R01, d₂') :: Rs₂⟩
  | 2 => ⟨.mDL, pushL01 0 L, (.R01, d₂ + 1) :: Rs₂⟩
  | z' + 3 => ⟨.mDL, pushL01 0 L, (.R01, 0) :: (.R0, z') :: (.R01, d₂) :: Rs₂⟩

def stepRight (isA : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match R with
  | [] => some ⟨.mDL, pushL01 0 L, [(.R01, 0)]⟩
  | (.R1, 0) :: Rs => if isA then none else some ⟨.mDL, L, pushR0 Rs⟩
  | (.R1, d + 1) :: Rs => if isA then none else some ⟨.mDL, L, pushR0 ((.R1, d) :: Rs)⟩
  | (.R01, d) :: Rs => some ⟨.mAR, pushL1 (2 * d + 1) L, Rs⟩
  | (.R0, 0) :: (_, 0) :: [] => some ⟨.mER, pushL01 1 L, []⟩
  | (.R0, 0) :: (_, 0) :: (.R1, 0) :: Rs₃ => some ⟨.mER, pushL01 1 L, Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R1, 1) :: Rs₃ => some ⟨.mDL, pushL01 1 L, pushR0 Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R1, 2) :: Rs₃ => some ⟨.mDL, pushL01 1 L, pushR01 0 Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R1, o' + 3) :: Rs₃ =>
      some ⟨.mDL, pushL01 1 L, (.R01, 0) :: (.R1, o') :: Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R0, 0) :: Rs₃ => some ⟨.mER, pushL01 1 L, Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R0, 1) :: Rs₃ => some ⟨.mER, pushL01 1 L, (.R0, 0) :: Rs₃⟩
  | (.R0, 0) :: (_, 0) :: (.R0, z₃ + 2) :: (_, d₃) :: Rs₄ =>
      some (bounceR0 (pushL01 1 L) z₃ d₃ Rs₄)
  | (.R0, 0) :: (_, 0) :: _ => none
  | (.R0, 0) :: (_, 1) :: Rs₂ => some ⟨.mDL, pushL01 1 L, pushR0 Rs₂⟩
  | (.R0, 0) :: (_, d₂ + 2) :: Rs₂ =>
      some ⟨.mDL, pushL01 1 L, (.R0, 0) :: (.R01, d₂) :: Rs₂⟩
  | (.R0, z + 1) :: (_, d₂) :: Rs₂ =>
      some (bounceR0 L z d₂ Rs₂)
  | (.R0, _) :: [] => none

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mDL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 1)], s.R⟩
      | (.L01, d) :: Ls => some ⟨.mDL, Ls, pushR01 d s.R⟩
      | (.L1, 0) :: Ls => some ⟨.mER, Ls, pushR0 s.R⟩
      | (.L1, 1) :: [] => some ⟨.mDL, [], pushR01 0 (pushR0 s.R)⟩
      | (.L1, 1) :: (_, 0) :: Ls₂ => some ⟨.mDL, pushL1 0 Ls₂, pushR01 0 (pushR0 s.R)⟩
      | (.L1, 1) :: (_, d₂ + 1) :: Ls₂ => some ⟨.mER, (.L01, d₂ + 2) :: Ls₂, s.R⟩
      | (.L1, 2) :: Ls => some ⟨.mER, pushL01 0 Ls, pushR0 s.R⟩
      | (.L1, 3) :: Ls => some ⟨.mER, (.L01, 0) :: (.L1, 0) :: Ls, pushR0 s.R⟩
      | (.L1, 4) :: Ls => some ⟨.mER, (.L01, 0) :: (.L1, 1) :: Ls, pushR0 s.R⟩
      | (.L1, 5) :: Ls => some ⟨.mER, (.L01, 0) :: (.L1, 2) :: Ls, pushR0 s.R⟩
      | (.L1, d + 6) :: Ls =>
          match s.R with
          | [] => some ⟨.mER, (.L01, 0) :: (.L1, d) :: Ls, [(.R0, 0), (.R01, 2)]⟩
          | _ :: _ => some ⟨.mER, (.L01, 0) :: (.L1, d + 3) :: Ls, pushR0 s.R⟩
  | .mAR => stepRight true s.L s.R
  | .mER => stepRight false s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mAR, [(.L1, 1)], [(.R01, 0)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (encCounterHalf specL s.L) {{4}}> (encCounterHalf specR s.R)
  | .mER => (encCounterHalf specL s.L) {{2}}> (encCounterHalf specR s.R)
  | .mDL => (encCounterHalf specL s.L) <{{1}} (encCounterHalf specR s.R)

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

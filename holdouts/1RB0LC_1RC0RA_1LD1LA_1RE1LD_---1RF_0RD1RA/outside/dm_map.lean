/-
Runnable copy of DeepMind's macro steps for 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/SolutionPart0.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/SolutionPart1.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/SolutionPart2.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1RC0RA_1LD1LA_1RE1LD_HHH1RF_0RD1RA/Proof.lean
    (pull request 109, open, commit 3392f63)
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

def perm204to626 : Fin 6 → Fin 6
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | 5 => 0

def mapCfg (f : Fin 6 → Fin 6) (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map f, c.tape⟩

inductive StackMode where
  | mCL
  | mBL
  | mAR
  | mER
  deriving DecidableEq, Repr

inductive TokL where
  | o1
  | w10
  deriving DecidableEq, Repr

inductive TokR where
  | t1
  | t01
  | t0
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .o1 => [1]
    | .w10 => [1, 0]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .t1 => [1]
    | .t01 => [0, 1]
    | .t0 => [0]
  stride _ := 1
  offset _ := 1
  base := []

def bumpL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | 1, [] => [(.w10, 0)]
  | k + 2, [] => [(.o1, k), (.w10, 0)]
  | k + 1, (.o1, d) :: rest => (.o1, d + k + 1) :: rest
  | k + 1, (.w10, d) :: rest => (.o1, k) :: (.w10, d) :: rest

def pushW10 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | k + 1, (.w10, d) :: rest => (.w10, d + k + 1) :: rest
  | k + 1, L => (.w10, k) :: L

def pushT1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.t1, d) :: rest => (.t1, d + k + 1) :: rest
  | k + 1, R => (.t1, k) :: R

def pushT01 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, (.t01, d) :: rest => (.t01, d + k + 1) :: rest
  | k + 1, R => (.t01, k) :: R

def push0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.t1, 0) :: rest => pushT01 1 rest
  | (.t1, d + 1) :: rest => (.t01, 0) :: (.t1, d) :: rest
  | (.t01, d) :: rest => (.t0, 0) :: (.t01, d) :: rest
  | (.t0, d) :: rest => (.t0, d + 1) :: rest

def stepMacroOrig (s : GuardedStackState StackMode TokL TokR) : Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode, s.L, s.R with
  | .mCL, [], [] => none
  | .mCL, [], (.t1, 0) :: rR => some ⟨.mER, [(.o1, 0), (.w10, 0)], rR⟩
  | .mCL, [], (.t1, 1) :: rR => some ⟨.mER, [(.o1, 0), (.w10, 0)], (.t1, 0) :: rR⟩
  | .mCL, [], (.t1, 2) :: rR => some ⟨.mAR, [(.w10, 0)], (.t1, 0) :: pushT01 1 (push0R rR)⟩
  | .mCL, [], (.t1, 3) :: rR => some ⟨.mAR, [(.w10, 0)], (.t1, 0) :: pushT01 2 rR⟩
  | .mCL, [], (.t1, d + 4) :: rR => some ⟨.mAR, [(.w10, 0)], (.t1, 0) :: (.t01, 1) :: (.t1, d) :: rR⟩
  | .mCL, [], (.t01, _) :: _ => none
  | .mCL, [], (.t0, _) :: _ => none
  | .mCL, (.o1, d) :: rL, R => some ⟨.mCL, rL, pushT1 (d + 1) R⟩
  | .mCL, (.w10, 0) :: rL, R => some ⟨.mER, bumpL 2 rL, R⟩
  | .mCL, (.w10, d + 1) :: rL, R => some ⟨.mER, (.o1, 1) :: (.w10, d) :: rL, R⟩
  | .mBL, [], R => some ⟨.mCL, [], pushT1 1 R⟩
  | .mBL, (.w10, 0) :: rL, R => some ⟨.mAR, bumpL 1 rL, pushT1 1 R⟩
  | .mBL, (.w10, d + 1) :: rL, R => some ⟨.mAR, (.o1, 0) :: (.w10, d) :: rL, pushT1 1 R⟩
  | .mBL, (.o1, d) :: rL, R =>
      if d % 2 == 1 then
        some ⟨.mBL, rL, pushT01 (d / 2 + 1) R⟩
      else
        match rL with
        | (.w10, 0) :: r2 => some ⟨.mCL, r2, pushT1 1 (pushT01 (d / 2 + 1) R)⟩
        | (.w10, 1) :: r2 => some ⟨.mER, bumpL 2 r2, pushT1 1 (pushT01 (d / 2 + 1) R)⟩
        | (.w10, r + 2) :: r2 =>
            some ⟨.mER, (.o1, 1) :: (.w10, r) :: r2, pushT1 1 (pushT01 (d / 2 + 1) R)⟩
        | _ => none
  | .mAR, L, [] => some ⟨.mCL, bumpL 1 L, [(.t1, 0)]⟩
  | .mAR, L, [(.t1, 0)] => some ⟨.mAR, pushW10 1 L, []⟩
  | .mAR, L, (.t1, 0) :: (.t01, m) :: rR =>
      some ⟨.mAR, pushW10 (m + 1) L, pushT1 1 rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR =>
      some ⟨.mBL, pushW10 1 L, (.t01, m) :: rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), pushT1 2 rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), (.t1, 1) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), (.t1, 0) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 1 (pushW10 1 L), (.t1, 0) :: (.t0, k) :: (.t01, m) :: rR⟩
  | .mAR, _, (.t1, 0) :: _ => none
  | .mAR, L, (.t1, 1) :: rR => some ⟨.mCL, L, pushT1 1 (push0R rR)⟩
  | .mAR, L, (.t1, 2) :: rR => some ⟨.mCL, L, (.t1, 0) :: pushT01 1 rR⟩
  | .mAR, L, (.t1, d + 3) :: rR => some ⟨.mCL, L, (.t1, 0) :: (.t01, 0) :: (.t1, d) :: rR⟩
  | .mAR, L, (.t01, m) :: rR => some ⟨.mBL, L, (.t01, m) :: rR⟩
  | .mAR, L, (.t0, 0) :: (.t01, 0) :: rR => some ⟨.mCL, bumpL 1 L, pushT1 2 rR⟩
  | .mAR, L, (.t0, 0) :: (.t01, m + 1) :: rR => some ⟨.mCL, bumpL 1 L, (.t1, 1) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t0, 1) :: (.t01, m) :: rR => some ⟨.mCL, bumpL 1 L, (.t1, 0) :: (.t01, m) :: rR⟩
  | .mAR, L, (.t0, k + 2) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 1 L, (.t1, 0) :: (.t0, k) :: (.t01, m) :: rR⟩
  | .mAR, _, (.t0, _) :: _ => none
  | .mER, _, [] => none
  | .mER, L, [(.t1, 0)] => some ⟨.mAR, bumpL 2 L, []⟩
  | .mER, L, (.t1, 0) :: (.t01, m) :: rR =>
      some ⟨.mAR, pushW10 m (bumpL 2 L), pushT1 1 rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 0) :: (.t01, m) :: rR =>
      some ⟨.mBL, bumpL 2 L, (.t01, m) :: rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 1) :: (.t01, 0) :: rR =>
      some ⟨.mCL, bumpL 3 L, pushT1 2 rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 1) :: (.t01, m + 1) :: rR =>
      some ⟨.mCL, bumpL 3 L, (.t1, 1) :: (.t01, m) :: rR⟩
  | .mER, L, (.t1, 0) :: (.t0, 2) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 3 L, (.t1, 0) :: (.t01, m) :: rR⟩
  | .mER, L, (.t1, 0) :: (.t0, k + 3) :: (.t01, m) :: rR =>
      some ⟨.mCL, bumpL 3 L, (.t1, 0) :: (.t0, k) :: (.t01, m) :: rR⟩
  | .mER, _, (.t1, 0) :: _ => none
  | .mER, L, (.t1, 1) :: rR => some ⟨.mBL, bumpL 1 L, push0R rR⟩
  | .mER, L, (.t1, 2) :: rR => some ⟨.mBL, bumpL 1 L, pushT01 1 rR⟩
  | .mER, L, (.t1, d + 3) :: rR => some ⟨.mBL, bumpL 1 L, (.t01, 0) :: (.t1, d) :: rR⟩
  | .mER, L, (.t01, m) :: rR => some ⟨.mER, bumpL (2 * (m + 1)) L, rR⟩
  | .mER, L, (.t0, 0) :: (.t01, m) :: rR =>
      some ⟨.mER, bumpL (2 * m + 1) (pushW10 1 L), rR⟩
  | .mER, _, (.t0, _) :: _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode, s.L, s.R with
  | .mCL, (.w10, 3) :: rL, (.t1, e + 7) :: rR =>
      some ⟨.mCL, rL, (.t1, 0) :: (.t01, 4) :: (.t1, 1) :: (.t01, 0) :: (.t1, e) :: rR⟩
  | _, _, _ => stepMacroOrig s

def evalCfg204 : GuardedStackState StackMode TokL TokR → Cfg (Fin 2) (Fin 6)
  | ⟨.mCL, L, R⟩ => encGuardedHalf specL L <{{(2 : Fin 6)}} encGuardedHalf specR R
  | ⟨.mBL, L, R⟩ => encGuardedHalf specL L <{{(1 : Fin 6)}} encGuardedHalf specR R
  | ⟨.mAR, L, R⟩ => encGuardedHalf specL L {{(0 : Fin 6)}}> encGuardedHalf specR R
  | ⟨.mER, L, R⟩ => encGuardedHalf specL L {{(4 : Fin 6)}}> encGuardedHalf specR R

def evalCfg626 (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  mapCfg perm204to626 (evalCfg204 s)

def start626 : GuardedStackState StackMode TokL TokR := ⟨.mAR, [(.w10, 0)], []⟩

def dmStart := start626
def dmStep (s : type_of% dmStart) : Option (type_of% dmStart) := stepStack s
def dmStr (s : type_of% dmStart) : String := cfgStr (evalCfg626 s)
def dmWid (s : type_of% dmStart) : Nat := cfgWid (evalCfg626 s)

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

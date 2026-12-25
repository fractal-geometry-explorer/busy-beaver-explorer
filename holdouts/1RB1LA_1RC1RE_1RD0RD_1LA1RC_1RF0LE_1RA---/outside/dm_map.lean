/-
Runnable copy of DeepMind's macro steps for 1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RA---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LA_1RC1RE_1RD0RD_1LA1RC_1RF0LE_1RAHHH.lean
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

abbrev Seg := Nat × Bool

def ones : Nat → List Seg
  | 0 => []
  | n + 1 => (1, false) :: ones n

inductive StackMode
  | mAL
  | mEL
  | mCR
  | mBR
  | mFR
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | RW
  deriving DecidableEq, Repr

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | k + 1, xs => (.L1, k) :: xs

def pushLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, (.LW, d) :: rest => (.LW, d + k + 1) :: rest
  | k + 1, xs => (.LW, k) :: xs

def pushL0OnL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, (.L0, 0) :: (.L1, d + 2) :: rest =>
      match d with
      | 0 => pushLW 1 rest
      | d' + 1 => (.LW, 0) :: (.L1, d') :: rest
  | c, rest => (.L0, 0) :: (.L1, c) :: rest

def pushL0One : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L1, c) :: rest => pushL0OnL1 c rest
  | xs => xs

def pushL10One : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, c) :: rest => (.L1, 0) :: pushL0OnL1 c rest
  | xs => pushL1 1 xs

def pushL10s : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | q + 1, xs => pushL10One (pushL10s q xs)

def pushRWToL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, (.L1, 0) :: rest => (.L1, 0) :: pushLW (k + 1) rest
  | k + 1, (.L1, c + 1) :: rest => (.L1, 0) :: (.LW, k) :: (.L1, c) :: rest
  | k + 1, xs => (.L1, 0) :: pushLW (k + 1) xs

def pushR1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | k + 1, xs => (.R1, k) :: xs

def pushRW : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, (.RW, d) :: rest => (.RW, d + k + 1) :: rest
  | k + 1, xs => (.RW, k) :: xs

def pushR0 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | k + 1, (.R0, d) :: rest => (.R0, d + k + 1) :: rest
  | k + 1, (.RW, d) :: rest => (.R0, k) :: (.RW, d) :: rest
  | k + 1, (.R1, 0) :: rest => (.R0, k) :: (.R1, 0) :: rest
  | k + 1, (.R1, 1) :: rest => (.R0, k) :: (.R1, 1) :: rest
  | k + 1, (.R1, 2) :: rest => (.R0, k) :: (.R1, 2) :: rest
  | k + 1, (.R1, 3) :: rest => (.R0, k) :: (.R1, 3) :: rest
  | k + 1, (.R1, rem1 + 4) :: rest =>
      let mid :=
        match rem1 with
        | 0 => pushRW 1 rest
        | r' + 1 => (.RW, 0) :: (.R1, r') :: rest
      match k with
      | 0 => mid
      | k' + 1 => (.R0, k') :: mid

def dropZeroPushR1One : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R1, 0)]
  | (.R0, 0) :: r2 => pushR1 1 r2
  | (.R0, d + 1) :: r2 => (.R1, 0) :: (.R0, d) :: r2
  | (.RW, 0) :: r2 => pushR1 6 r2
  | (.RW, d + 1) :: r2 => (.R1, 5) :: (.RW, d) :: r2
  | (.R1, _) :: _ => [(.R1, 0)]

def finishOdd (lMid : List (TokL × ℕ)) (restR : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  ⟨.mAL, pushL0One lMid, dropZeroPushR1One restR⟩

def sweepR1 (ones : ℕ) (L : List (TokL × ℕ)) (restR : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let q := ones / 2
  let lMid := pushL10s q L
  if ones % 2 == 0 then ⟨.mCR, lMid, restR⟩
  else finishOdd lMid restR

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], s.R⟩
      | (.L0, _) :: restL => some ⟨.mBR, pushL1 1 restL, s.R⟩
      | (.LW, 0) :: restL => some ⟨.mBR, (.L1, 1) :: (.L0, 0) :: pushL1 3 restL, s.R⟩
      | (.LW, d + 1) :: restL => some ⟨.mBR, (.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d) :: restL, s.R⟩
      | (.L1, d) :: restL => some ⟨.mAL, restL, pushR1 (d + 1) s.R⟩
  | .mEL =>
      match s.L with
      | [] => some ⟨.mFR, [(.L1, 0)], s.R⟩
      | (.L0, _) :: restL => some ⟨.mFR, pushL1 1 restL, s.R⟩
      | (.L1, d) :: restL => some ⟨.mEL, restL, pushR0 (d + 1) s.R⟩
      | (.LW, d) :: restL =>
          match s.R with
          | (.R0, 4) :: restR =>
              some ⟨.mEL, restL, (.R0, 4) :: pushRW (d + 1) restR⟩
          | (.R0, z + 5) :: restR =>
              some ⟨.mEL, restL, (.R0, 4) :: (.RW, d) :: (.R0, z) :: restR⟩
          | _ =>
              match d with
              | 0 => some ⟨.mFR, (.L1, 1) :: (.L0, 0) :: pushL1 3 restL, s.R⟩
              | d' + 1 => some ⟨.mFR, (.L1, 1) :: (.L0, 0) :: (.L1, 2) :: (.LW, d') :: restL, s.R⟩
  | .mFR =>
      match s.R with
      | [] => some ⟨.mBR, pushL1 2 s.L, []⟩
      | (.R1, _) :: _ => none
      | (.RW, 0) :: restR => some ⟨.mAL, pushL1 1 s.L, pushR1 5 restR⟩
      | (.RW, d + 1) :: restR => some ⟨.mAL, pushL1 1 s.L, (.R1, 4) :: (.RW, d) :: restR⟩
      | (.R0, 0) :: (.R1, c) :: r2 => some ⟨.mAL, pushL1 1 s.L, (.R1, c) :: r2⟩
      | (.R0, 0) :: (.RW, 0) :: r2 => some ⟨.mEL, pushL1 3 s.L, pushR0 1 (pushR1 3 r2)⟩
      | (.R0, 0) :: (.RW, w + 1) :: r2 => some ⟨.mEL, pushL1 3 s.L, (.R0, 0) :: (.R1, 2) :: (.RW, w) :: r2⟩
      | (.R0, 0) :: _ => none
      | (.R0, 1) :: restR => some ⟨.mBR, pushL1 2 s.L, restR⟩
      | (.R0, 2) :: restR => some ⟨.mBR, pushL1 2 s.L, (.R0, 0) :: restR⟩
      | (.R0, 3) :: restR => some ⟨.mBR, pushL1 2 s.L, (.R0, 1) :: restR⟩
      | (.R0, 4) :: restR => some ⟨.mAL, pushL1 4 s.L, pushR1 1 restR⟩
      | (.R0, d + 5) :: restR => some ⟨.mAL, pushL1 4 s.L, (.R1, 0) :: (.R0, d) :: restR⟩
  | .mCR =>
      match s.R with
      | [] => some ⟨.mAL, pushL1 1 s.L, [(.R1, 0)]⟩
      | (.RW, d) :: restR => some ⟨.mCR, pushRWToL (d + 1) s.L, restR⟩
      | (.R1, d) :: restR => some (sweepR1 (d + 1) s.L restR)
      | (.R0, 0) :: (.R1, b) :: r2 => some (sweepR1 b (pushL1 2 s.L) r2)
      | (.R0, 0) :: (.RW, 0) :: r2 => some ⟨.mAL, pushL1 1 s.L, pushR1 6 r2⟩
      | (.R0, 0) :: (.RW, w + 1) :: r2 => some ⟨.mAL, pushL1 1 s.L, (.R1, 5) :: (.RW, w) :: r2⟩
      | (.R0, 0) :: _ => none
      | (.R0, 1) :: restR => some ⟨.mAL, pushL1 1 s.L, pushR1 1 restR⟩
      | (.R0, d + 2) :: restR => some ⟨.mAL, pushL1 1 s.L, (.R1, 0) :: (.R0, d) :: restR⟩
  | .mBR =>
      match s.R with
      | [] => some ⟨.mCR, pushL1 1 s.L, []⟩
      | (.RW, 0) :: restR => some ⟨.mCR, pushL1 1 s.L, pushR1 5 restR⟩
      | (.RW, d + 1) :: restR => some (sweepR1 5 (pushL1 1 s.L) ((.RW, d) :: restR))
      | (.R0, 0) :: restR => some ⟨.mCR, pushL1 1 s.L, restR⟩
      | (.R0, 1) :: (.R1, b) :: r2 => some (sweepR1 b (pushL1 3 s.L) r2)
      | (.R0, 1) :: (.RW, 0) :: r2 => some ⟨.mAL, pushL1 2 s.L, pushR1 6 r2⟩
      | (.R0, 1) :: (.RW, w + 1) :: r2 => some ⟨.mAL, pushL1 2 s.L, (.R1, 5) :: (.RW, w) :: r2⟩
      | (.R0, 1) :: _ => none
      | (.R0, 2) :: restR => some ⟨.mAL, pushL1 2 s.L, pushR1 1 restR⟩
      | (.R0, d + 3) :: restR => some ⟨.mAL, pushL1 2 s.L, (.R1, 0) :: (.R0, d) :: restR⟩
      | (.R1, 0) :: [] => some ⟨.mFR, pushL1 2 s.L, []⟩
      | (.R1, 0) :: (.RW, _) :: _ => none
      | (.R1, 0) :: (.R0, 0) :: r2 => some ⟨.mFR, pushL1 2 s.L, r2⟩
      | (.R1, 0) :: (.R0, 1) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 0) :: r2⟩
      | (.R1, 0) :: (.R0, 2) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 1) :: r2⟩
      | (.R1, 0) :: (.R0, 3) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 2) :: r2⟩
      | (.R1, 0) :: (.R0, 4) :: r2 => some ⟨.mFR, pushL1 2 s.L, (.R0, 3) :: r2⟩
      | (.R1, 0) :: (.R0, 5) :: r2 => some ⟨.mAL, pushL1 6 s.L, pushR1 1 r2⟩
      | (.R1, 0) :: (.R0, rd + 6) :: r2 => some ⟨.mAL, pushL1 6 s.L, (.R1, 0) :: (.R0, rd) :: r2⟩
      | (.R1, 0) :: (.R1, _) :: _ => none
      | (.R1, 1) :: restR => some ⟨.mEL, pushL1 1 s.L, pushR0 1 restR⟩
      | (.R1, d + 2) :: restR => some ⟨.mEL, pushL1 1 s.L, pushR0 1 ((.R1, d) :: restR)⟩

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L0 => [0]
    | .L1 => [1]
    | .LW => [0, 1, 0, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R0 => [0]
    | .R1 => [1]
    | .RW => [0, 1, 1, 1, 1, 1]
  stride _ := 1
  offset _ := 1
  base := []

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAL => l <{{0}} r
  | .mEL => l <{{4}} r
  | .mCR => l {{2}}> r
  | .mBR => l {{1}}> r
  | .mFR => l {{5}}> r

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mBR, [(.L1, 0)], []⟩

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

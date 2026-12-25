/-
Runnable copy of DeepMind's macro steps for 1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RD---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LE_0LC0RF_1LD1LC_1RA0RD_0LA1LA_1RDHHH/Proof.lean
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

inductive StackMode where
  | mAR
  | mBR0
  | mBR1
  | mCL
  | mDR
  | mEL
  deriving DecidableEq, Repr

inductive TokL where
  | z
  | o
  | w
  deriving DecidableEq, Repr

inductive TokR where
  | z
  | o
  | w2
  | w4
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .z => [0]
    | .o => [1]
    | .w => [0, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .z => [0]
    | .o => [1]
    | .w2 => [0, 1]
    | .w4 => [0, 0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def peelL (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def peelR (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def pushOL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.o, d) :: rest => (.o, d + n + 1) :: rest
  | n + 1, L => (.o, n) :: L

def pushWL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.w, d) :: rest => (.w, d + n + 1) :: rest
  | n + 1, L => (.w, n) :: L

def pushZL : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | _ + 1, [] => []
  | n + 1, (.z, d) :: rest => (.z, d + n + 1) :: rest
  | n + 1, (.w, d) :: rest => (.z, n + 1) :: pushOL 3 (peelL .w d rest)
  | 1, (.o, d + 2) :: rest =>
      match d with
      | 0 => pushWL 1 rest
      | d' + 1 => pushWL 1 ((.o, d') :: rest)
  | n + 1, (.o, d) :: rest => (.z, n) :: (.o, d) :: rest

def pushOR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.o, d) :: rest => (.o, d + n + 1) :: rest
  | n + 1, R => (.o, n) :: R

def pushW2R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.w2, d) :: rest => (.w2, d + n + 1) :: rest
  | n + 1, R => (.w2, n) :: R

def pushW4R : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | n + 1, (.w4, d) :: rest => (.w4, d + n + 1) :: rest
  | n + 1, R => (.w4, n) :: R

def pushZR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | _ + 1, [] => []
  | 1, (.o, d) :: rest => pushW2R 1 (peelR .o d rest)
  | 3, (.o, d) :: rest => pushW4R 1 (peelR .o d rest)
  | n + 1, (.o, d) :: rest => (.z, n) :: (.o, d) :: rest
  | 1, (.z, 1) :: (.o, d₂) :: rest => pushW4R 1 (peelR .o d₂ rest)
  | n + 1, (.z, d) :: rest => (.z, d + n + 1) :: rest
  | 2, (.w2, d) :: rest => pushW4R 1 (peelR .w2 d rest)
  | n + 1, (.w2, d) :: rest => (.z, n + 1) :: pushOR 1 (peelR .w2 d rest)
  | n + 1, (.w4, d) :: rest => (.z, n + 3) :: pushOR 1 (peelR .w4 d rest)

def stepAZeroL : List (TokL × ℕ) → Option (List (TokL × ℕ))
  | [] => some [(.o, 0)]
  | (.z, d) :: rest => some (pushOL 1 (pushZL d rest))
  | (.w, d) :: rest => some (pushOL 4 (peelL .w d rest))
  | (.o, _) :: _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mCL =>
    match s.L with
    | [] => some ⟨.mAR, [(.o, 0)], pushOR 1 s.R⟩
    | (.o, d) :: rest => some ⟨.mCL, rest, pushOR (d + 1) s.R⟩
    | (.w, d) :: rest => some ⟨.mDR, pushZL 1 (pushOL 2 (peelL .w d rest)), pushOR 1 s.R⟩
    | (.z, 0) :: (.o, d₂) :: rest₂ => some ⟨.mDR, pushZL 1 (peelL .o d₂ rest₂), pushOR 1 s.R⟩
    | (.z, 0) :: _ => none
    | (.z, d + 1) :: rest => some ⟨.mAR, pushOL 1 (pushZL d rest), pushOR 1 s.R⟩
  | .mEL =>
    match s.L with
    | [] => some ⟨.mBR0, [(.o, 0)], pushZR 1 s.R⟩
    | (.w, d) :: rest => some ⟨.mEL, rest, pushW2R 1 (pushW4R d (pushZR 2 s.R))⟩
    | (.o, d) :: rest =>
      if d % 2 == 1 then
        some ⟨.mEL, rest, pushW2R (d / 2 + 1) s.R⟩
      else
        match stepAZeroL rest with
        | some L' => some ⟨.mBR1, L', pushW2R (d / 2) s.R⟩
        | none => none
    | (.z, 0) :: (.o, 0) :: rest₂ => some ⟨.mEL, rest₂, pushZR 2 s.R⟩
    | (.z, 0) :: (.o, 1) :: rest₂ =>
      match stepAZeroL rest₂ with
      | some L' => some ⟨.mBR1, L', pushZR 2 s.R⟩
      | none => none
    | (.z, 0) :: _ => none
    | (.z, d + 1) :: rest => some ⟨.mBR0, pushOL 1 (pushZL d rest), pushZR 1 s.R⟩
  | .mAR =>
    match s.R with
    | [] => some ⟨.mCL, pushOL 1 s.L, []⟩
    | (.o, d) :: rest => some ⟨.mEL, s.L, pushZR 1 (peelR .o d rest)⟩
    | (.z, d) :: rest => some ⟨.mCL, pushOL 1 s.L, pushZR d rest⟩
    | (.w4, d) :: rest => some ⟨.mCL, pushOL 1 s.L, pushZR 2 (pushOR 1 (peelR .w4 d rest))⟩
    | (.w2, d + 2) :: rest =>
      let rem := match d with | 0 => rest | d' + 1 => (.w2, d') :: rest
      let L2 := pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 s.L))))
      some ⟨.mEL, L2, pushZR 1 rem⟩
    | (.w2, 1) :: rest =>
      let L2 := pushZL 1 (pushOL 1 (pushZL 1 (pushOL 1 s.L)))
      some ⟨.mDR, L2, rest⟩
    | (.w2, 0) :: [] =>
      some ⟨.mDR, pushOL 1 (pushZL 1 (pushOL 1 s.L)), []⟩
    | (.w2, 0) :: (.o, _) :: _ => none
    | (.w2, 0) :: (.w4, d₂) :: rest₂ =>
      let L2 := pushOL 3 (pushWL d₂ (pushZL 1 (pushOL 1 s.L)))
      some ⟨.mBR1, L2, rest₂⟩
    | (.w2, 0) :: (.z, 1) :: (.o, d₃) :: rest₃ =>
      let L2 := pushOL 2 (pushZL 1 (pushOL 1 s.L))
      some ⟨.mEL, L2, pushZR 1 (peelR .o d₃ rest₃)⟩
    | (.w2, 0) :: (.z, d₂ + 3) :: rest₂ =>
      let L2 := pushOL 3 (pushZL 1 (pushOL 1 s.L))
      some ⟨.mCL, L2, pushZR (d₂ + 1) rest₂⟩
    | (.w2, 0) :: _ => none
  | .mBR0 =>
    match s.R with
    | (.o, _) :: _ => none
    | _ => some ⟨.mCL, s.L, s.R⟩
  | .mBR1 =>
    match s.R with
    | [] => some ⟨.mDR, pushOL 1 (pushZL 1 s.L), []⟩
    | (.o, _) :: _ => none
    | (.w4, d₂) :: rest₂ =>
      some ⟨.mBR1, pushOL 3 (pushWL d₂ (pushZL 1 s.L)), rest₂⟩
    | (.w2, 0) :: rest₂ =>
      some ⟨.mDR, pushZL 1 (pushOL 1 (pushZL 1 s.L)), rest₂⟩
    | (.w2, d₂ + 1) :: rest₂ =>
      let rem₂ := match d₂ with | 0 => rest₂ | d' + 1 => (.w2, d') :: rest₂
      let L2 := pushOL 1 (pushZL 1 (pushOL 1 (pushZL 1 s.L)))
      some ⟨.mEL, L2, pushZR 1 rem₂⟩
    | (.z, 1) :: (.o, d₃) :: rest₃ =>
      some ⟨.mEL, pushOL 2 (pushZL 1 s.L), pushZR 1 (peelR .o d₃ rest₃)⟩
    | (.z, d₂ + 3) :: rest₂ =>
      some ⟨.mCL, pushOL 3 (pushZL 1 s.L), pushZR (d₂ + 1) rest₂⟩
    | (.z, _) :: _ => none
  | .mDR =>
    match s.R with
    | [] => some ⟨.mCL, pushOL 2 s.L, []⟩
    | (.o, d) :: rest => some ⟨.mDR, pushZL (d + 1) s.L, rest⟩
    | (.w2, d) :: rest => some ⟨.mEL, pushOL 1 s.L, pushZR 1 (peelR .w2 d rest)⟩
    | (.w4, d) :: rest => some ⟨.mCL, pushOL 2 s.L, pushW2R 1 (peelR .w4 d rest)⟩
    | (.z, 1) :: (.o, 0) :: rest₂ => some ⟨.mBR1, pushOL 2 s.L, rest₂⟩
    | (.z, d + 3) :: rest => some ⟨.mCL, pushOL 2 s.L, pushZR (d + 2) rest⟩
    | (.z, _) :: _ => none

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mBR0, [(.o, 0)], []⟩

abbrev eL (L : List (TokL × ℕ)) : ListBlank (Fin 2) := encGuardedHalf specL L

abbrev eR (R : List (TokR × ℕ)) : ListBlank (Fin 2) := encGuardedHalf specR R

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => (eL s.L) {{(0 : Fin 6)}}> (eR s.R)
  | .mBR0 => (eL s.L) {{(1 : Fin 6)}}> (eR s.R)
  | .mBR1 => (eL s.L) {{(1 : Fin 6)}}> (ListBlank.cons (1 : Fin 2) (eR s.R))
  | .mCL => (eL s.L) <{{(2 : Fin 6)}} (eR s.R)
  | .mDR => (eL s.L) {{(3 : Fin 6)}}> (eR s.R)
  | .mEL => (eL s.L) <{{(4 : Fin 6)}} (eR s.R)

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

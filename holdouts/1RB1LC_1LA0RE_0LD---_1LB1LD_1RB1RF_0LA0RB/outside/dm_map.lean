/-
Runnable copy of DeepMind's macro steps for 1RB1LC_1LA0RE_0LD---_1LB1LD_1RB1RF_0LA0RB.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LC_1LA0RE_0LDHHH_1LB1LD_1RB1RF_0LA0RB/Proof.lean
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
  | mAL
  | mBR
  | mDL
  | mER
  deriving DecidableEq, Repr

inductive TokL where
  | L0
  | L1
  | L01
  | L001
  deriving DecidableEq, Repr

inductive TokR where
  | R0
  | R1
  | R01
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word | .L0 => [0] | .L1 => [1] | .L01 => [0, 1] | .L001 => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word | .R0 => [0] | .R1 => [1] | .R01 => [0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def pushLOne : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + 1) :: rest
  | L => (.L1, 0) :: L

def pushLZero : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: r => (.L0, d + 1) :: r
  | (.L1, 0) :: (.L01, dr) :: r => (.L01, dr + 1) :: r
  | (.L1, 0) :: (.L0, 0) :: (.L1, d2) :: r2 => (.L01, 1) :: (.L1, d2 - 1) :: r2
  | (.L1, 0) :: r => (.L01, 0) :: r
  | (.L1, d + 1) :: r => (.L0, 0) :: (.L1, d + 1) :: r
  | (.L01, 0) :: (.L001, dr) :: r => (.L001, dr + 1) :: r
  | (.L01, 0) :: r => (.L001, 0) :: r
  | (.L01, 1) :: (.L1, d2) :: r2 => (.L0, 0) :: (.L01, 1) :: (.L1, d2) :: r2
  | (.L01, d + 1) :: r => (.L001, 0) :: (.L01, d) :: r
  | (.L001, d) :: r => (.L0, 0) :: (.L001, d) :: r

def pushL01 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L01, k)]
  | (.L01, d) :: r => (.L01, d + k + 1) :: r
  | (.L1, d) :: r =>
      match k with
      | 0 => (.L0, 0) :: (.L1, d + 1) :: r
      | k' + 1 => (.L01, k' + 1) :: (.L1, d) :: r
  | (.L0, 0) :: (.L1, d2) :: r2 => (.L01, k + 1) :: (.L1, d2 - 1) :: r2
  | L => (.L01, k) :: L

def pushL001 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.L001, k)]
  | (.L001, d) :: r => (.L001, d + k + 1) :: r
  | (.L1, d) :: r =>
      match k with
      | 0 => (.L0, 1) :: (.L1, d + 1) :: r
      | k' + 1 => (.L001, k') :: (.L0, 1) :: (.L1, d + 1) :: r
  | (.L0, 0) :: (.L1, d2) :: r2 =>
      match k with
      | 0 => (.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2
      | k' + 1 => (.L001, k') :: (.L0, 0) :: (.L01, 1) :: (.L1, d2 - 1) :: r2
  | L => (.L001, k) :: L

def pushL001m : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, L => pushL001 m L

def pushL010m : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | 1, L => pushLZero (pushLOne (pushLZero L))
  | m + 2, L => pushL01 0 (pushL001 m (pushLZero L))

def popLBit : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, 0) :: r => r
  | (.L0, d + 1) :: r => (.L0, d) :: r
  | (.L1, 0) :: r => r
  | (.L1, d + 1) :: r => (.L1, d) :: r
  | (.L01, 0) :: r => pushLOne r
  | (.L01, d + 1) :: r => pushLOne (pushL01 d r)
  | (.L001, 0) :: r => pushL01 0 r
  | (.L001, d + 1) :: r => pushL01 0 ((.L001, d) :: r)

def pushROnesSucc (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, d) :: r => (.R1, d + k + 1) :: r
  | R => (.R1, k) :: R

def pushROne (R : List (TokR × ℕ)) : List (TokR × ℕ) := pushROnesSucc 0 R

def pushRZero : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R1, 0) :: (.R01, dr) :: r => (.R01, dr + 1) :: r
  | (.R1, 0) :: r => (.R01, 0) :: r
  | (.R1, d + 1) :: r => (.R0, 0) :: (.R1, d + 1) :: r
  | R => (.R0, 0) :: R

def pushR01 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R01, k)]
  | (.R01, d) :: r => (.R01, d + k + 1) :: r
  | (.R1, d) :: r =>
      match k with
      | 0 => (.R0, 0) :: (.R1, d + 1) :: r
      | k' + 1 => (.R01, k') :: (.R0, 0) :: (.R1, d + 1) :: r
  | R => (.R01, k) :: R

def pushR6b1 (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R01, 0) :: (.R0, 0) :: pushROnesSucc 2 R

def pushR6bm : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | k + 1, R => pushR6b1 (pushR6bm k R)

def isR1Head : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => true
  | _ => false

def finishC : List (TokL × ℕ) → List (TokR × ℕ) → GuardedStackState StackMode TokL TokR
  | [], Rc => ⟨.mDL, [], pushRZero Rc⟩
  | (.L0, 0) :: tail, Rc => ⟨.mDL, tail, pushRZero Rc⟩
  | (.L0, 1) :: tail, Rc => ⟨.mDL, pushLZero tail, pushRZero Rc⟩
  | (.L0, 2) :: tail, Rc => ⟨.mAL, tail, pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, 3) :: tail, Rc => ⟨.mBR, pushLOne tail, pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, 4) :: tail, Rc => ⟨.mBR, pushLOne (pushLZero tail), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, 5) :: tail, Rc => ⟨.mBR, pushLOne (pushLZero (pushLZero tail)), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L0, d + 6) :: tail, Rc => ⟨.mBR, pushLOne ((.L0, d + 2) :: tail), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L01, 0) :: tail, Rc => ⟨.mDL, tail, pushROne (pushRZero Rc)⟩
  | (.L01, 1) :: tail, Rc => ⟨.mER, pushLZero tail, pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L01, d + 2) :: tail, Rc => ⟨.mER, pushLZero (pushL01 d tail), pushROnesSucc 1 (pushRZero Rc)⟩
  | (.L001, d) :: tail, Rc =>
      let r1 := pushR01 0 (pushRZero Rc)
      let r2 := pushR6bm (d / 2) r1
      if d % 2 == 0 then ⟨.mDL, tail, r2⟩
      else finishC tail (pushROnesSucc 2 r2)
  | (.L1, _) :: tail, Rc => ⟨.mDL, tail, pushRZero Rc⟩

def transBR1 (L : List (TokL × ℕ)) (rd : ℕ) (rrest : List (TokR × ℕ)) :
    GuardedStackState StackMode TokL TokR :=
  let lb := pushL010m ((rd + 1) / 3) L
  match (rd + 1) % 3 with
  | 0 => ⟨.mBR, lb, rrest⟩
  | 1 => ⟨.mER, pushLZero lb, rrest⟩
  | _ => ⟨.mDL, lb, pushR01 0 rrest⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAL => (encGuardedHalf specL s.L) <{{0}} (encGuardedHalf specR s.R)
  | .mBR => (encGuardedHalf specL s.L) {{1}}> (encGuardedHalf specR s.R)
  | .mDL => (encGuardedHalf specL s.L) <{{3}} (encGuardedHalf specR s.R)
  | .mER => (encGuardedHalf specL s.L) {{4}}> (encGuardedHalf specR s.R)

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mAL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], s.R⟩
      | (.L1, 0) :: rest => some (finishC rest (pushROne s.R))
      | (.L1, _ + 1) :: _ => none
      | L => some ⟨.mBR, pushLOne (popLBit L), s.R⟩
  | .mBR =>
      match s.R with
      | [] => some ⟨.mAL, s.L, [(.R1, 0)]⟩
      | (.R0, _) :: rest => some ⟨.mAL, s.L, pushROne rest⟩
      | (.R01, 0) :: rest => some ⟨.mAL, s.L, pushROnesSucc 1 rest⟩
      | (.R01, d + 1) :: rest => some ⟨.mAL, s.L, (.R1, 1) :: (.R01, d) :: rest⟩
      | (.R1, d) :: rest => some (transBR1 s.L d rest)
  | .mER =>
      match s.R with
      | [] => some ⟨.mBR, pushLOne s.L, []⟩
      | (.R01, d) :: rest => some ⟨.mER, pushL01 d s.L, rest⟩
      | (.R0, _) :: (.R1, rd) :: rrest => some (transBR1 (pushLOne s.L) rd rrest)
      | (.R0, _) :: _ => none
      | (.R1, d) :: rest =>
          let q3 := (d + 1) / 3
          let lb := pushL001m q3 s.L
          match (d + 1) % 3 with
          | 0 => some ⟨.mER, lb, rest⟩
          | 1 =>
              if q3 ≥ 1 then some ⟨.mDL, popLBit lb, pushR01 0 rest⟩
              else
                match s.L with
                | [] => some ⟨.mDL, [], pushR01 0 rest⟩
                | (.L1, _) :: _ => none
                | (tl, ld) :: lrest =>
                    if ld ≤ 1 then some ⟨.mDL, popLBit ((tl, ld) :: lrest), pushR01 0 rest⟩
                    else some ⟨.mAL, pushLOne ((tl, ld) :: lrest), rest⟩
          | _ =>
              match rest with
              | (.R0, 0) :: (.R1, rd) :: rrest =>
                  some (transBR1 (pushLOne (pushLOne lb)) (rd + 1) rrest)
              | _ => some ⟨.mBR, pushLZero (pushLOne lb), rest⟩
  | .mDL =>
      match s.L with
      | [] => some ⟨.mBR, [(.L1, 0)], pushROnesSucc 1 s.R⟩
      | (.L0, 0) :: (.L1, ld) :: r2 => some ⟨.mER, pushLZero (popLBit ((.L1, ld) :: r2)), pushROne s.R⟩
      | (.L0, 0) :: (.L01, 0) :: r2 => some (finishC r2 (pushROnesSucc 2 s.R))
      | (.L0, 0) :: (.L01, ld + 1) :: r2 => some (finishC (pushL01 ld r2) (pushROnesSucc 2 s.R))
      | (.L0, 0) :: (.L001, 0) :: r2 => some ⟨.mBR, pushLOne (pushLOne r2), pushROnesSucc 1 s.R⟩
      | (.L0, 0) :: (.L001, ld + 1) :: r2 => some ⟨.mBR, pushLOne (pushLOne ((.L001, ld) :: r2)), pushROnesSucc 1 s.R⟩
      | (.L0, 0) :: _ => none
      | (.L0, 1) :: rest => some ⟨.mAL, rest, pushROnesSucc 1 s.R⟩
      | (.L0, 2) :: rest => some ⟨.mBR, pushLOne rest, pushROnesSucc 1 s.R⟩
      | (.L0, 3) :: rest => some ⟨.mBR, pushLOne (pushLZero rest), pushROnesSucc 1 s.R⟩
      | (.L0, 4) :: rest => some ⟨.mBR, pushLOne (pushLZero (pushLZero rest)), pushROnesSucc 1 s.R⟩
      | (.L0, d + 5) :: rest => some ⟨.mBR, pushLOne ((.L0, d + 2) :: rest), pushROnesSucc 1 s.R⟩
      | (.L01, d) :: rest =>
          if !isR1Head s.R then some ⟨.mDL, rest, pushR01 d s.R⟩
          else
            match d with
            | 0 => some ⟨.mER, pushLZero rest, pushROne s.R⟩
            | d' + 1 => some ⟨.mER, pushLZero (pushL01 d' rest), pushROne s.R⟩
      | (.L001, d) :: rest =>
          let rm := pushR6bm ((d + 1) / 2) s.R
          if (d + 1) % 2 == 0 then some ⟨.mDL, rest, rm⟩
          else some (finishC rest (pushROnesSucc 2 rm))
      | (.L1, d) :: rest => some ⟨.mDL, rest, pushROnesSucc d s.R⟩

def s₀ : GuardedStackState StackMode TokL TokR := ⟨.mBR, [(.L1, 0)], []⟩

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

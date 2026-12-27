/-
Runnable copy of DeepMind's macro steps for 1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RA---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart0.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart1.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart2.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart3.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart4.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart5.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/SolutionPart6.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LC_1LA0RE_0LD0LB_1RA1LD_0RC1RF_0RAHHH/Proof.lean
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

inductive StackMode where
  | mAR
  | mBL
  | mCL
  | mDL
  | mER
  deriving DecidableEq, Repr

inductive TokL where
  | L0
  | L1
  | L01
  | L011
  deriving DecidableEq, Repr

inductive TokR where
  | R0
  | R1
  | R001
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word | .L0 => [0] | .L1 => [1] | .L01 => [0, 1] | .L011 => [0, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word | .R0 => [0] | .R1 => [1] | .R001 => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def push011L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L011, d) :: rest => (.L011, d + k + 1) :: rest
  | xs => (.L011, k) :: xs

def push1L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | xs => (.L1, k) :: xs

def push01L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L01, d) :: rest => (.L01, d + k + 1) :: rest
  | (.L1, 0) :: rest =>
      match k with
      | 0 => push011L 0 rest
      | k' + 1 => (.L01, k') :: push011L 0 rest
  | (.L1, d + 1) :: rest =>
      match k with
      | 0 => (.L011, 0) :: (.L1, d) :: rest
      | k' + 1 => (.L01, k') :: (.L011, 0) :: (.L1, d) :: rest
  | xs => (.L01, k) :: xs

def push0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L1, 0) :: rest => push01L 0 rest
  | (.L1, 1) :: rest => push011L 0 rest
  | (.L1, d + 2) :: rest => (.L011, 0) :: (.L1, d) :: rest
  | (.L01, d) :: rest => (.L0, 0) :: (.L01, d) :: rest
  | (.L011, d) :: rest => (.L0, 0) :: (.L011, d) :: rest

def push10L (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.L1, 0) :: push0L xs

def push101101L (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.L1, 0) :: push011L 0 (push01L 0 xs)

def push011L_opt : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | k + 1, xs => push011L k xs

def push001R (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R001, d) :: rest => (.R001, d + k + 1) :: rest
  | xs => (.R001, k) :: xs

def push1R (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | xs => (.R1, k) :: xs

def push0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, 0) :: (.R1, 0) :: rest => push001R 0 rest
  | (.R0, 0) :: (.R1, d1 + 1) :: rest => (.R001, 0) :: (.R1, d1) :: rest
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R1, d) :: rest => (.R0, 0) :: (.R1, d) :: rest
  | (.R001, d) :: rest => (.R0, 0) :: (.R001, d) :: rest

def push01R (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R0, 0) :: push1R 0 xs

def push011R (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R0, 0) :: push1R 1 xs

def push0101R (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: push1R 0 xs

def push10R (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R1, 0) :: push0R xs

def push110R (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R1, 1) :: push0R xs

def push1001R (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  (.R1, 0) :: push001R 0 xs

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mBL =>
      match s.L with
      | [] => some ⟨.mER, [(.L01, 0)], s.R⟩
      | (.L011, d) :: rest => some ⟨.mBL, rest, push001R d s.R⟩
      | (.L1, 0) :: rest => some ⟨.mER, push0L rest, s.R⟩
      | (.L1, d + 1) :: rest => some ⟨.mER, push0L ((.L1, d) :: rest), s.R⟩
      | (.L01, 0) :: rest => some ⟨.mCL, rest, push01R s.R⟩
      | (.L01, 1) :: rest => some ⟨.mDL, rest, push1001R s.R⟩
      | (.L01, 2) :: rest => some ⟨.mAR, push1L 1 rest, push1001R s.R⟩
      | (.L01, d + 3) :: rest => some ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, push1001R s.R⟩
      | (.L0, 0) :: (.L011, 0) :: rest2 => some ⟨.mER, push01L 0 (push1L 1 rest2), s.R⟩
      | (.L0, 0) :: (.L011, d2 + 1) :: rest2 =>
          some ⟨.mER, (.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2, s.R⟩
      | (.L0, 0) :: (.L01, 0) :: rest2 => some ⟨.mER, push011L 0 rest2, s.R⟩
      | (.L0, 0) :: (.L01, d2 + 1) :: rest2 =>
          some ⟨.mER, (.L011, 0) :: (.L01, d2) :: rest2, s.R⟩
      | (.L0, 1) :: rest => some ⟨.mER, push01L 0 rest, s.R⟩
      | (.L0, d + 2) :: rest => some ⟨.mER, (.L01, 0) :: (.L0, d) :: rest, s.R⟩
      | _ => none
  | .mCL =>
      match s.L with
      | [] => some ⟨.mDL, [], push0R s.R⟩
      | (.L0, 0) :: rest => some ⟨.mDL, rest, push0R s.R⟩
      | (.L0, 1) :: rest => some ⟨.mAR, push1L 0 rest, push0R s.R⟩
      | (.L0, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, (.L1, 0) :: (.L0, d) :: rest, push0R s.R⟩
          | [] =>
              match d with
              | 0 =>
                  match rest with
                  | (.L01, 0) :: rest2 => some ⟨.mER, push011L 0 rest2, [(.R001, 0)]⟩
                  | (.L01, d2 + 1) :: rest2 =>
                      some ⟨.mER, (.L011, 0) :: (.L01, d2) :: rest2, [(.R001, 0)]⟩
                  | (.L011, 0) :: rest2 => some ⟨.mER, push01L 0 (push1L 1 rest2), [(.R001, 0)]⟩
                  | (.L011, d2 + 1) :: rest2 =>
                      some ⟨.mER, (.L011, 0) :: (.L1, 0) :: (.L011, d2) :: rest2, [(.R001, 0)]⟩
                  | _ => none
              | 1 => some ⟨.mER, push01L 0 rest, [(.R001, 0)]⟩
              | d' + 2 => some ⟨.mER, (.L01, 0) :: (.L0, d') :: rest, [(.R001, 0)]⟩
      | (.L01, 0) :: rest => some ⟨.mDL, rest, push10R s.R⟩
      | (.L01, 1) :: rest => some ⟨.mAR, push1L 1 rest, push10R s.R⟩
      | (.L01, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, push10R s.R⟩
          | [] =>
              match d with
              | 0 => some ⟨.mER, push011L 0 rest, [(.R001, 0)]⟩
              | d' + 1 => some ⟨.mER, (.L011, 0) :: (.L01, d') :: rest, [(.R001, 0)]⟩
      | (.L1, 0) :: rest => some ⟨.mBL, rest, push0R s.R⟩
      | (.L1, 1) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mER, push0L rest, push0R s.R⟩
          | [] => some ⟨.mAR, push10L rest, []⟩
      | (.L1, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mER, push0L ((.L1, d) :: rest), push0R s.R⟩
          | [] => some ⟨.mAR, push10L ((.L1, d) :: rest), []⟩
      | (.L011, 0) :: rest => some ⟨.mDL, push1L 1 rest, push0R s.R⟩
      | (.L011, 1) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, push1L 2 rest, push110R s.R⟩
          | [] => some ⟨.mAR, push101101L rest, []⟩
      | (.L011, d + 2) :: rest =>
          match s.R with
          | _ :: _ => some ⟨.mAR, (.L1, 2) :: (.L011, d) :: rest, push110R s.R⟩
          | [] => some ⟨.mAR, (.L1, 0) :: (.L011, 0) :: (.L01, 0) :: (.L011, d) :: rest, []⟩
  | .mDL =>
      match s.L with
      | [] => some ⟨.mAR, [(.L1, 0)], s.R⟩
      | (.L1, d) :: rest => some ⟨.mDL, rest, push1R d s.R⟩
      | (.L0, 0) :: rest => some ⟨.mAR, push1L 0 rest, s.R⟩
      | (.L0, d + 1) :: rest => some ⟨.mAR, (.L1, 0) :: (.L0, d) :: rest, s.R⟩
      | (.L01, 0) :: rest => some ⟨.mAR, push1L 1 rest, s.R⟩
      | (.L01, d + 1) :: rest => some ⟨.mAR, (.L1, 1) :: (.L01, d) :: rest, s.R⟩
      | (.L011, 0) :: rest => some ⟨.mAR, push1L 2 rest, s.R⟩
      | (.L011, d + 1) :: rest => some ⟨.mAR, (.L1, 2) :: (.L011, d) :: rest, s.R⟩
  | .mAR =>
      match s.R with
      | [] => some ⟨.mCL, s.L, [(.R0, 0), (.R1, 0)]⟩
      | (.R1, 0) :: rest => some ⟨.mCL, s.L, push0R rest⟩
      | (.R1, d + 1) :: rest => some ⟨.mCL, s.L, (.R0, 0) :: (.R1, d) :: rest⟩
      | (.R001, 0) :: rest => some ⟨.mCL, s.L, push011R rest⟩
      | (.R001, d + 1) :: rest => some ⟨.mCL, s.L, (.R0, 0) :: (.R1, 1) :: (.R001, d) :: rest⟩
      | (.R0, 1) :: rest => some ⟨.mCL, s.L, push01R rest⟩
      | (.R0, d + 2) :: rest => some ⟨.mCL, s.L, (.R0, 0) :: (.R1, 0) :: (.R0, d) :: rest⟩
      | (.R0, 0) :: (.R001, 0) :: rest2 => some ⟨.mCL, s.L, push0101R rest2⟩
      | (.R0, 0) :: (.R001, d2 + 1) :: rest2 =>
          some ⟨.mCL, s.L, (.R0, 0) :: (.R1, 0) :: (.R0, 0) :: (.R1, 0) :: (.R001, d2) :: rest2⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 => some ⟨.mER, push01L 0 s.L, rest2⟩
      | (.R0, 0) :: (.R1, 1) :: rest2 =>
          match rest2 with
          | [] => some ⟨.mAR, push01L 1 s.L, []⟩
          | (.R0, 0) :: rest3 => some ⟨.mAR, push01L 1 s.L, rest3⟩
          | (.R0, 1) :: rest3 => some ⟨.mAR, push01L 1 s.L, (.R0, 0) :: rest3⟩
          | (.R0, 2) :: rest3 => some ⟨.mCL, push01L 1 s.L, push01R rest3⟩
          | (.R0, d3 + 3) :: rest3 =>
              some ⟨.mCL, push01L 1 s.L, (.R0, 0) :: (.R1, 0) :: (.R0, d3) :: rest3⟩
          | (.R001, d3) :: rest3 =>
              some ⟨.mER, push011L_opt d3 (push01L 2 s.L), rest3⟩
          | _ => none
      | (.R0, 0) :: (.R1, _ + 2) :: _ => none
      | _ => none
  | .mER =>
      match s.R with
      | [] => some ⟨.mDL, push0L s.L, []⟩
      | (.R001, d) :: rest => some ⟨.mER, push011L d s.L, rest⟩
      | (.R0, 1) :: rest => some ⟨.mDL, push0L s.L, (.R0, 0) :: rest⟩
      | (.R0, d + 2) :: rest =>
          match s.L with
          | _ :: _ => some ⟨.mDL, push0L s.L, (.R0, d + 1) :: rest⟩
          | [] =>
              match d with
              | 0 => some ⟨.mBL, [], push001R 0 rest⟩
              | d' + 1 => some ⟨.mBL, [], (.R001, 0) :: (.R0, d') :: rest⟩
      | (.R0, 0) :: (.R001, d2) :: rest2 => some ⟨.mDL, push0L s.L, (.R001, d2) :: rest2⟩
      | (.R0, 0) :: (.R1, 0) :: rest2 =>
          match s.L, rest2 with
          | [], (.R0, d3) :: rest3 => some ⟨.mDL, [(.L0, 0), (.L01, 0)], (.R0, d3) :: rest3⟩
          | _, _ => some ⟨.mBL, push0L s.L, push0R rest2⟩
      | (.R0, 0) :: (.R1, 1) :: rest2 => some ⟨.mBL, push0L s.L, (.R0, 0) :: (.R1, 0) :: rest2⟩
      | (.R0, 0) :: (.R1, d2 + 2) :: rest2 =>
          match s.L with
          | _ :: _ => some ⟨.mBL, push0L s.L, (.R0, 0) :: (.R1, d2 + 1) :: rest2⟩
          | [] => some ⟨.mBL, [(.L0, 0), (.L01, 0)], (.R0, 0) :: (.R1, d2) :: rest2⟩
      | (.R1, 0) :: rest =>
          match rest with
          | [] => some ⟨.mAR, push01L 0 s.L, []⟩
          | (.R0, 0) :: rest2 => some ⟨.mAR, push01L 0 s.L, rest2⟩
          | (.R0, 1) :: rest2 => some ⟨.mAR, push01L 0 s.L, (.R0, 0) :: rest2⟩
          | (.R0, 2) :: rest2 => some ⟨.mCL, push01L 0 s.L, push01R rest2⟩
          | (.R0, d2 + 3) :: rest2 =>
              some ⟨.mCL, push01L 0 s.L, (.R0, 0) :: (.R1, 0) :: (.R0, d2) :: rest2⟩
          | (.R001, d2) :: rest2 =>
              some ⟨.mER, push011L_opt d2 (push01L 1 s.L), rest2⟩
          | _ => none
      | (.R1, _ + 1) :: _ => none
      | _ => none

def evalStackCfg735 (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encGuardedHalf specL s.L
  let r := encGuardedHalf specR s.R
  match s.mode with
  | .mAR => l {{1}}> r
  | .mBL => l <{{2}} r
  | .mCL => l <{{3}} r
  | .mDL => l <{{0}} r
  | .mER => l {{4}}> r

def permQ339 : Fin 6 → Fin 6
  | 0 => 3 | 1 => 0 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 5

def permCfg339 (c : Cfg (Fin 2) (Fin 6)) : Cfg (Fin 2) (Fin 6) :=
  ⟨c.q.map permQ339, c.tape⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  permCfg339 (evalStackCfg735 s)

def s339_0 : GuardedStackState StackMode TokL TokR := ⟨.mCL, [], [(.R0, 0), (.R1, 0)]⟩

def dmStart := s339_0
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

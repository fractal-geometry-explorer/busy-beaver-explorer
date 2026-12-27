/-
Runnable copy of DeepMind's macro steps for 1RB0RD_1LC1LB_---1LD_1RA0RE_1RD0LF_1LE0LD.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart0.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart1.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart2.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart3.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/SolutionPart4.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0RD_1LC1LB_HHH1LD_1RA0RE_1RD0LF_1LE0LD/Proof.lean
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
  | mDR0
  | mDR1
  | mER
  | mBL
  | mCL
  | mFL
  deriving DecidableEq, Repr

inductive TokL where
  | L01
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR where
  | R01
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .L01 => [0, 1]
    | .L0 => [0]
    | .L1 => [1]
  stride := fun _ => 1
  offset
    | .L01 => 1
    | .L0 => 2
    | .L1 => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .R01 => [0, 1]
    | .R0 => [0]
    | .R1 => [1]
  stride := fun _ => 1
  offset
    | .R01 => 1
    | .R0 => 2
    | .R1 => 1
  base := []

def push01L (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | [] => [(.L01, n')]
      | (.L01, d) :: rest => (.L01, d + n' + 1) :: rest
      | (.L0, d) :: rest => (.L01, n') :: (.L0, d) :: rest
      | (.L1, d) :: rest => (.L01, n') :: (.L1, d) :: rest

def push1nL (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | n' + 1 =>
      match L with
      | [] => [(.L1, n')]
      | (.L1, d) :: rest => (.L1, d + n' + 1) :: rest
      | (.L0, d) :: rest => (.L1, n') :: (.L0, d) :: rest
      | (.L01, d) :: rest => (.L1, n') :: (.L01, d) :: rest

def push0_1L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L1, 0) :: rest => push01L 1 rest
  | (.L1, d + 1) :: rest => (.L01, 0) :: (.L1, d) :: rest
  | (.L01, 0) :: rest => (.L0, 0) :: push1nL 1 rest
  | (.L01, d + 1) :: rest => (.L0, 0) :: (.L1, 0) :: (.L01, d) :: rest

def push0nL (n : ℕ) (L : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => L
  | 1 => push0_1L L
  | m + 2 =>
      match L with
      | [] => []
      | (.L0, d) :: rest => (.L0, d + m + 2) :: rest
      | (.L1, d) :: rest => (.L0, m) :: (.L1, d) :: rest
      | (.L01, 0) :: rest => (.L0, m + 1) :: push1nL 1 rest
      | (.L01, d + 1) :: rest => (.L0, m + 1) :: (.L1, 0) :: (.L01, d) :: rest

def push01R (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => R
  | n' + 1 =>
      match R with
      | [] => [(.R01, n')]
      | (.R01, d) :: rest => (.R01, d + n' + 1) :: rest
      | (.R0, d) :: rest => (.R01, n') :: (.R0, d) :: rest
      | (.R1, d) :: rest => (.R01, n') :: (.R1, d) :: rest

def push1nR (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => R
  | n' + 1 =>
      match R with
      | [] => [(.R1, n')]
      | (.R1, d) :: rest => (.R1, d + n' + 1) :: rest
      | (.R0, d) :: rest => (.R1, n') :: (.R0, d) :: rest
      | (.R01, d) :: rest => (.R1, n') :: (.R01, d) :: rest

def push0_1R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 1) :: rest
  | (.R1, 0) :: rest => push01R 1 rest
  | (.R1, d + 1) :: rest => (.R01, 0) :: (.R1, d) :: rest
  | (.R01, 0) :: rest => (.R0, 0) :: push1nR 1 rest
  | (.R01, d + 1) :: rest => (.R0, 0) :: (.R1, 0) :: (.R01, d) :: rest

def push0nR (n : ℕ) (R : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => R
  | 1 => push0_1R R
  | m + 2 =>
      match R with
      | [] => []
      | (.R0, d) :: rest => (.R0, d + m + 2) :: rest
      | (.R1, d) :: rest => (.R0, m) :: (.R1, d) :: rest
      | (.R01, 0) :: rest => (.R0, m + 1) :: push1nR 1 rest
      | (.R01, d + 1) :: rest => (.R0, m + 1) :: (.R1, 0) :: (.R01, d) :: rest

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .mDR0 =>
      match s.R with
      | [] => some ⟨.mCL, push1nL 1 s.L, [(.R1, 0)]⟩
      | (.R01, d) :: Rs => some ⟨.mDR0, push01L (d + 1) s.L, Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mER, push0_1L s.L, Rs⟩
      | (.R1, 1) :: Rs => some ⟨.mFL, push0_1L s.L, push0_1R Rs⟩
      | (.R1, d + 2) :: Rs => some ⟨.mFL, push0_1L s.L, push0_1R ((.R1, d) :: Rs)⟩
      | (.R0, d + 1) :: Rs => some ⟨.mCL, push1nL 1 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, 0) :: (.R1, d1) :: Rs2 => some ⟨.mBL, push1nL 2 s.L, (.R1, d1) :: Rs2⟩
  | .mDR1 =>
      match s.R with
      | [] => some ⟨.mCL, push1nL 2 s.L, [(.R1, 0)]⟩
      | (.R01, d) :: Rs => some ⟨.mDR0, push01L (d + 1) (push1nL 1 s.L), Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mER, push0_1L (push1nL 1 s.L), Rs⟩
      | (.R1, 1) :: Rs => some ⟨.mFL, push0_1L (push1nL 1 s.L), push0_1R Rs⟩
      | (.R1, d + 2) :: Rs => some ⟨.mFL, push0_1L (push1nL 1 s.L), push0_1R ((.R1, d) :: Rs)⟩
      | (.R0, d + 1) :: Rs => some ⟨.mCL, push1nL 2 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, 0) :: (.R1, d1) :: Rs2 => some ⟨.mBL, push1nL 3 s.L, (.R1, d1) :: Rs2⟩
  | .mER =>
      match s.R with
      | [] => some ⟨.mDR1, s.L, []⟩
      | (.R01, d) :: Rs => some ⟨.mER, push01L (d + 1) s.L, Rs⟩
      | (.R1, 0) :: Rs => some ⟨.mFL, s.L, push0_1R Rs⟩
      | (.R1, d + 1) :: Rs => some ⟨.mFL, s.L, push0_1R ((.R1, d) :: Rs)⟩
      | (.R0, d + 2) :: Rs => some ⟨.mCL, push1nL 2 s.L, push1nR 1 (push0nR d Rs)⟩
      | (.R0, 1) :: [] => none
      | (.R0, 1) :: (.R0, _) :: _ => none
      | (.R0, 1) :: (.R01, _) :: _ => none
      | (.R0, 1) :: (.R1, d1) :: Rs2 => some ⟨.mBL, push1nL 3 s.L, (.R1, d1) :: Rs2⟩
      | (.R0, 0) :: [] => none
      | (.R0, 0) :: (.R0, _) :: _ => none
      | (.R0, 0) :: (.R01, _) :: _ => none
      | (.R0, 0) :: (.R1, 0) :: Rs2 => some ⟨.mDR0, push0_1L (push1nL 2 s.L), Rs2⟩
      | (.R0, 0) :: (.R1, 1) :: Rs2 => some ⟨.mER, push0nL 2 (push1nL 2 s.L), Rs2⟩
      | (.R0, 0) :: (.R1, 2) :: Rs2 => some ⟨.mFL, push0nL 2 (push1nL 2 s.L), push0_1R Rs2⟩
      | (.R0, 0) :: (.R1, d1 + 3) :: Rs2 =>
          some ⟨.mFL, push0nL 2 (push1nL 2 s.L), push0_1R ((.R1, d1) :: Rs2)⟩
  | .mBL =>
      match s.L with
      | [] => none
      | (.L1, d) :: Ls => some ⟨.mBL, Ls, push1nR (d + 1) s.R⟩
      | (.L0, _) :: _ => none
      | (.L01, 1) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 Ls), push1nR 1 s.R⟩
      | (.L01, d + 2) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d) :: Ls)), push1nR 1 s.R⟩
      | (.L01, 0) :: [] => some ⟨.mDR0, [(.L01, 0)], push1nR 1 s.R⟩
      | (.L01, 0) :: (.L1, 0) :: Ls2 => some ⟨.mER, push0_1L Ls2, push1nR 2 s.R⟩
      | (.L01, 0) :: (.L1, d2 + 1) :: Ls2 => some ⟨.mER, push0_1L ((.L1, d2) :: Ls2), push1nR 2 s.R⟩
      | (.L01, 0) :: (.L0, d2) :: Ls2 => some ⟨.mDR0, push01L 1 (push0nL (d2 + 1) Ls2), push1nR 1 s.R⟩
      | (.L01, 0) :: (.L01, _) :: _ => none
  | .mCL =>
      match s.L with
      | [] => some ⟨.mDR0, [(.L01, 0)], s.R⟩
      | (.L0, d) :: Ls => some ⟨.mDR0, push01L 1 (push0nL (d + 1) Ls), s.R⟩
      | (.L01, 0) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 Ls), s.R⟩
      | (.L01, d + 1) :: Ls => some ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d) :: Ls)), s.R⟩
      | (.L1, 0) :: Ls => some ⟨.mER, push0_1L Ls, push1nR 1 s.R⟩
      | (.L1, d + 1) :: Ls => some ⟨.mER, push0_1L ((.L1, d) :: Ls), push1nR 1 s.R⟩
  | .mFL =>
      match s.L with
      | [] => some ⟨.mDR1, [], push1nR 1 s.R⟩
      | (.L01, d) :: Ls => some ⟨.mFL, Ls, push01R (d + 1) s.R⟩
      | (.L0, d) :: Ls => some ⟨.mDR1, push0nL d Ls, push1nR 1 s.R⟩
      | (.L1, 1) :: Ls => some ⟨.mER, push0_1L Ls, push0_1R s.R⟩
      | (.L1, d + 2) :: Ls => some ⟨.mER, push0_1L ((.L1, d) :: Ls), push0_1R s.R⟩
      | (.L1, 0) :: Ls =>
          match s.R with
          | [] => some ⟨.mER, Ls, [(.R1, 1)]⟩
          | (.R0, dR) :: Rs => some ⟨.mER, Ls, push1nR 2 (push0nR (dR + 1) Rs)⟩
          | (.R01, 0) :: Rs => some ⟨.mER, Ls, push1nR 3 Rs⟩
          | (.R01, dR + 1) :: Rs => some ⟨.mER, Ls, (.R1, 2) :: (.R01, dR) :: Rs⟩
          | (.R1, dR) :: Rs =>
              match Ls with
              | [] => some ⟨.mBL, [], (.R1, dR + 2) :: Rs⟩
              | (.L1, _) :: _ => none
              | (.L0, _ + 1) :: _ => none
              | (.L0, 0) :: [] => none
              | (.L0, 0) :: (.L0, _) :: _ => none
              | (.L0, 0) :: (.L01, _) :: _ => none
              | (.L0, 0) :: (.L1, 0) :: Ls3 => some ⟨.mBL, push01L 1 Ls3, (.R1, dR + 2) :: Rs⟩
              | (.L0, 0) :: (.L1, 1) :: Ls3 => some ⟨.mER, push0_1L Ls3, (.R1, dR + 4) :: Rs⟩
              | (.L0, 0) :: (.L1, d3 + 2) :: Ls3 =>
                  some ⟨.mER, push0_1L ((.L1, d3) :: Ls3), (.R1, dR + 4) :: Rs⟩
              | (.L01, 0) :: Ls2 => some ⟨.mBL, Ls2, (.R1, dR + 3) :: Rs⟩
              | (.L01, 1) :: Ls2 => some ⟨.mBL, (.L01, 0) :: Ls2, (.R1, dR + 3) :: Rs⟩
              | (.L01, 2) :: Ls2 => some ⟨.mDR0, push0_1L (push1nL 2 Ls2), (.R1, dR + 4) :: Rs⟩
              | (.L01, d2 + 3) :: Ls2 =>
                  some ⟨.mDR0, push0_1L (push1nL 2 ((.L01, d2) :: Ls2)), (.R1, dR + 4) :: Rs⟩

def s₀ : GuardedStackState StackMode TokL TokR :=
  ⟨.mCL, [], [(.R1, 0)]⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mDR0 => (encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)
  | .mDR1 => (([1] : List (Fin 2)) +> encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)
  | .mER => (encGuardedHalf specL s.L) {{4}}> (encGuardedHalf specR s.R)
  | .mBL => (encGuardedHalf specL s.L) <{{1}} (encGuardedHalf specR s.R)
  | .mCL => (([1] : List (Fin 2)) +> encGuardedHalf specL s.L) <{{2}} (encGuardedHalf specR s.R)
  | .mFL => (encGuardedHalf specL s.L) <{{5}} (encGuardedHalf specR s.R)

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

/-
Runnable copy of DeepMind's macro steps for 1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_---1RE.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart0.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart1.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart2.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart3.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart4.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart5.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart6.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/SolutionPart7.lean
    (pull request 109, open, commit 3392f63)
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RF_1LC0RB_1RD0LC_1LE1RA_0RC1LB_HHH1RE/Proof.lean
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

inductive StackMode
  | rA
  | rB
  | lC
  | rD
  | lE
  deriving DecidableEq, Repr

inductive TokL
  | LZ
  | LO
  | LW
  deriving DecidableEq, Repr

inductive TokR
  | RZ
  | RO
  | RT
  deriving DecidableEq, Repr

def specL : GuardedStackSpec (Fin 2) TokL where
  word
    | .LZ => [0]
    | .LO => [1]
    | .LW => [0, 0, 1, 1, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def specR : GuardedStackSpec (Fin 2) TokR where
  word
    | .RZ => [0]
    | .RO => [1]
    | .RT => [0, 0, 1]
  stride := fun _ => 1
  offset := fun _ => 1
  base := []

def decLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.LW, d) :: rest

def pushLW : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LW, d) :: rest => (.LW, d + n + 1) :: rest
  | n + 1, xs => (.LW, n) :: xs

def pushLO : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | n + 1, (.LO, d) :: rest => (.LO, d + n + 1) :: rest
  | n + 1, xs => (.LO, n) :: xs

def pushLZ : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.LZ, d) :: (.LO, e + 2) :: rest =>
      let mid := match e with
        | 0 => pushLW 1 rest
        | r + 1 => (.LW, 0) :: (.LO, r) :: rest
      match d + n with
      | 0 => mid
      | z + 1 => (.LZ, z) :: mid
  | n + 1, (.LZ, d) :: rest => (.LZ, d + n + 1) :: rest
  | n + 2, (.LO, e + 2) :: rest =>
      let mid := match e with
        | 0 => pushLW 1 rest
        | r + 1 => (.LW, 0) :: (.LO, r) :: rest
      match n with
      | 0 => mid
      | z + 1 => (.LZ, z) :: mid
  | n + 1, xs => (.LZ, n) :: xs

def decRZ : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RZ, d) :: rest

def decRO : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RO, d) :: rest

def decRT : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.RT, d) :: rest

def pushRT : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.RT, d) :: rest => (.RT, d + n + 1) :: rest
  | n + 1, xs => (.RT, n) :: xs

def pushRO : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | n + 1, (.RO, d) :: rest => (.RO, d + n + 1) :: rest
  | n + 1, xs => (.RO, n) :: xs

def pushRZ : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, (.RZ, d) :: (.RO, e) :: rest =>
      let mid := match e with
        | 0 => pushRT 1 rest
        | r + 1 => (.RT, 0) :: (.RO, r) :: rest
      match d + n with
      | 0 => mid
      | z + 1 => (.RZ, z) :: mid
  | n + 1, (.RZ, d) :: rest => (.RZ, d + n + 1) :: rest
  | n + 2, (.RO, e) :: rest =>
      let mid := match e with
        | 0 => pushRT 1 rest
        | r + 1 => (.RT, 0) :: (.RO, r) :: rest
      match n with
      | 0 => mid
      | z + 1 => (.RZ, z) :: mid
  | n + 1, xs => (.RZ, n) :: xs

def repRTRO1 : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, acc => acc
  | k + 1, acc => (.RT, 0) :: (.RO, 1) :: repRTRO1 k acc

def pushR00111Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | k + 1, xs => repRTRO1 k ((.RT, 0) :: pushRO 2 xs)

def pushL111Drop0 : List (TokL × ℕ) → List (TokL × ℕ)
  | (.LZ, 0) :: rest => pushLO 3 rest
  | (.LZ, d + 1) :: rest => (.LO, 2) :: (.LZ, d) :: rest
  | (.LW, d) :: rest => (.LO, 2) :: (.LZ, 0) :: pushLO 3 (decLW d rest)
  | xs => xs

def pushL013kDrop0 (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.LZ, 0) :: rest => (.LZ, 0) :: pushLO (3 * k) rest
  | (.LZ, d + 1) :: rest => (.LZ, 0) :: (.LO, 3 * k - 1) :: (.LZ, d) :: rest
  | (.LW, d) :: rest => (.LZ, 0) :: (.LO, 3 * k - 1) :: (.LZ, 0) :: pushLO 3 (decLW d rest)
  | xs => xs

def flipTop0R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.RO, 0)]
  | (.RZ, 0) :: rest => pushRO 1 rest
  | (.RZ, d + 1) :: rest => (.RO, 0) :: (.RZ, d) :: rest
  | (.RT, d) :: rest => (.RO, 0) :: (.RZ, 0) :: pushRO 1 (decRT d rest)
  | xs => xs

def flipTop0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => [(.LO, 0)]
  | (.LZ, 0) :: rest => pushLO 1 rest
  | (.LZ, d + 1) :: rest => (.LO, 0) :: (.LZ, d) :: rest
  | (.LW, d) :: rest => (.LO, 0) :: (.LZ, 0) :: pushLO 3 (decLW d rest)
  | xs => xs

def drop1Flip0R : List (TokR × ℕ) → List (TokR × ℕ)
  | (.RZ, 1) :: rest => pushRO 1 rest
  | (.RZ, d + 2) :: rest => (.RO, 0) :: (.RZ, d) :: rest
  | (.RT, d) :: rest => pushRO 2 (decRT d rest)
  | xs => xs

def pushR111Drop0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.RO, 2)]
  | (.RZ, 0) :: rest => pushRO 3 rest
  | (.RZ, d + 1) :: rest => (.RO, 2) :: (.RZ, d) :: rest
  | (.RT, d) :: rest => (.RO, 2) :: (.RZ, 0) :: pushRO 1 (decRT d rest)
  | xs => xs

def stepRE (L1 : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GuardedStackState StackMode TokL TokR)
  | [] => some ⟨.rD, (.LO, 0) :: (.LZ, 0) :: L1, []⟩
  | (.RZ, 0) :: (.RO, e) :: rest2 =>
      some ⟨.lC, pushLZ 1 L1, pushRZ 1 (decRO e rest2)⟩
  | (.RZ, 0) :: (.RT, e) :: rest2 =>
      some ⟨.lC, L1, pushRO 4 (decRT e rest2)⟩
  | (.RZ, 0) :: _ => none
  | (.RZ, 1) :: rest => some ⟨.rD, (.LO, 0) :: (.LZ, 0) :: L1, rest⟩
  | (.RZ, 2) :: rest => some ⟨.lC, L1, pushRO 3 rest⟩
  | (.RZ, d + 3) :: rest => some ⟨.lC, L1, (.RO, 2) :: (.RZ, d) :: rest⟩
  | (.RT, 0) :: rest => some ⟨.rA, (.LO, 1) :: (.LZ, 0) :: L1, rest⟩
  | (.RT, d + 1) :: rest => some ⟨.lC, (.LO, 2) :: (.LZ, 0) :: L1, pushRO 2 (decRT d rest)⟩
  | (.RO, _) :: _ => none

def stepStack (s : GuardedStackState StackMode TokL TokR) :
    Option (GuardedStackState StackMode TokL TokR) :=
  match s.mode with
  | .rB =>
      match s.R with
      | [] => some ⟨.lC, s.L, [(.RO, 0)]⟩
      | (.RT, d) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.rB, pushL013kDrop0 (d + 1) s.L, Rt⟩
          | (.LW, _) :: _ => some ⟨.rB, pushL013kDrop0 (d + 1) s.L, Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RT, d) :: Rt)⟩
      | (.RO, d) :: Rt =>
          let L1 := pushLZ (d + 1) s.L
          match Rt with
          | (.RT, _) :: _ => some ⟨.rB, L1, Rt⟩
          | (.RZ, 1) :: Rt2 => some ⟨.rB, pushL111Drop0 L1, Rt2⟩
          | (.RZ, 2) :: Rt2 => some ⟨.lC, pushL111Drop0 L1, pushRO 1 Rt2⟩
          | (.RZ, e + 3) :: Rt2 => some ⟨.lC, pushL111Drop0 L1, (.RO, 0) :: (.RZ, e) :: Rt2⟩
          | _ => some ⟨.lC, L1, flipTop0R Rt⟩
      | (.RZ, 1) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.rB, pushL111Drop0 s.L, Rt⟩
          | (.LW, _) :: _ => some ⟨.rB, pushL111Drop0 s.L, Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RZ, 1) :: Rt)⟩
      | (.RZ, 2) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, pushRO 1 Rt⟩
          | (.LW, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, pushRO 1 Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RZ, 2) :: Rt)⟩
      | (.RZ, d + 3) :: Rt =>
          match s.L with
          | (.LZ, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, (.RO, 0) :: (.RZ, d) :: Rt⟩
          | (.LW, _) :: _ => some ⟨.lC, pushL111Drop0 s.L, (.RO, 0) :: (.RZ, d) :: Rt⟩
          | _ => some ⟨.lC, s.L, flipTop0R ((.RZ, d + 3) :: Rt)⟩
      | (.RZ, 0) :: Rt => some ⟨.lC, s.L, flipTop0R ((.RZ, 0) :: Rt)⟩
  | .lC =>
      match s.L with
      | [] => some ⟨.rD, [(.LO, 0)], s.R⟩
      | (.LW, d) :: Lt =>
          match s.R with
          | [] => some ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d + 1) []⟩
          | (.RZ, e) :: Rt =>
              some ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d + 1) (decRZ e Rt)⟩
          | (.RT, e) :: Rt =>
              some ⟨.lC, Lt, (.RZ, 0) :: pushR00111Rep (d + 1) ((.RZ, 0) :: pushRO 1 (decRT e Rt))⟩
          | (.RO, _) :: _ => some ⟨.rD, flipTop0L ((.LW, d) :: Lt), s.R⟩
      | (.LO, d) :: Lt =>
          let R1 := pushRZ (d + 1) s.R
          match Lt with
          | (.LW, _) :: _ => some ⟨.lC, Lt, R1⟩
          | (.LZ, 1) :: Lt2 => some ⟨.lC, Lt2, pushR111Drop0 R1⟩
          | (.LZ, _ + 2) :: _ =>
              some (if s.R.isEmpty then ⟨.lC, Lt, []⟩ else ⟨.rD, flipTop0L Lt, R1⟩)
          | _ => some ⟨.rD, flipTop0L Lt, R1⟩
      | (.LZ, 1) :: Lt =>
          match s.R with
          | (.RO, _) :: _ => some ⟨.rD, flipTop0L ((.LZ, 1) :: Lt), s.R⟩
          | _ => some ⟨.lC, Lt, pushR111Drop0 s.R⟩
      | (.LZ, d) :: Lt => some ⟨.rD, flipTop0L ((.LZ, d) :: Lt), s.R⟩
  | .rD =>
      match s.R with
      | (.RO, 0) :: Rt => some ⟨.rA, pushLO 1 s.L, Rt⟩
      | (.RO, 1) :: _ => none
      | (.RO, 2) :: Rt => stepRE (pushLO 3 s.L) Rt
      | (.RO, d + 3) :: Rt => some ⟨.rB, pushLZ (d + 2) (pushLO 2 s.L), Rt⟩
      | R =>
          match s.L with
          | [(.LO, 0)] => some ⟨.lC, [], pushR111Drop0 R⟩
          | (.LO, 0) :: (.LZ, 0) :: Lt2 => some ⟨.lC, Lt2, pushR111Drop0 R⟩
          | (.LO, 0) :: _ :: _ => some ⟨.lE, s.L, flipTop0R R⟩
          | (.LO, dL + 3) :: Lt =>
              let Lnew := pushLZ 3 ((.LO, dL + 1) :: Lt)
              match R with
              | [] => some ⟨.rB, Lnew, []⟩
              | (.RZ, 0) :: Rt => some ⟨.rB, Lnew, Rt⟩
              | R => some ⟨.lC, Lnew, drop1Flip0R R⟩
          | _ => none
  | .lE =>
      match s.L with
      | (.LO, 0) :: (.LZ, 1) :: Lt2 => some ⟨.rD, pushLO 1 Lt2, pushRO 2 s.R⟩
      | (.LO, 0) :: (.LZ, d₂ + 2) :: Lt2 => some ⟨.rD, (.LO, 0) :: (.LZ, d₂) :: Lt2, pushRO 2 s.R⟩
      | (.LO, 0) :: (.LW, d₂) :: Lt2 => some ⟨.rD, pushLO 4 (decLW d₂ Lt2), pushRO 2 s.R⟩
      | _ => none
  | .rA =>
      match s.R with
      | [] => some ⟨.lC, pushLO 1 s.L, [(.RO, 0)]⟩
      | (.RZ, 0) :: Rt => some ⟨.rB, pushLO 1 s.L, Rt⟩
      | (.RZ, d + 1) :: Rt => some ⟨.lC, pushLO 1 s.L, drop1Flip0R ((.RZ, d + 1) :: Rt)⟩
      | (.RT, d) :: Rt => some ⟨.lC, pushLO 1 s.L, drop1Flip0R ((.RT, d) :: Rt)⟩
      | (.RO, 0) :: _ => none
      | (.RO, 1) :: Rt => stepRE (pushLO 2 s.L) Rt
      | (.RO, d + 2) :: Rt => some ⟨.rB, pushLZ (d + 2) (pushLO 1 s.L), Rt⟩

def startState : GuardedStackState StackMode TokL TokR :=
  ⟨.lC, [(.LO, 0)], [(.RO, 0)]⟩

def evalStackCfg (s : GuardedStackState StackMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .rA => (encGuardedHalf specL s.L) {{0}}> (encGuardedHalf specR s.R)
  | .rB => (encGuardedHalf specL s.L) {{1}}> (encGuardedHalf specR s.R)
  | .lC => (encGuardedHalf specL s.L) <{{2}} (encGuardedHalf specR s.R)
  | .rD => (encGuardedHalf specL s.L) {{3}}> (encGuardedHalf specR s.R)
  | .lE => (encGuardedHalf specL s.L) <{{4}} (encGuardedHalf specR s.R)

def dmStart := startState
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

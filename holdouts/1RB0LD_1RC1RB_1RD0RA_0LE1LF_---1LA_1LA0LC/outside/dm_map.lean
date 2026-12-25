/-
Runnable copy of DeepMind's macro steps for 1RB0LD_1RC1RB_1RD0RA_0LE1LF_---1LA_1LA0LC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LD_1RC1RB_1RD0RA_0LE1LF_HHH1LA_1LA0LC/PriorGuarded.lean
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
  | mSEP0
  | mSEP1
  | mC
  | mE10
  | mE11
  | mF10
  | mF11
  deriving DecidableEq, Repr

inductive TokL
  | L0
  | L1
  | L03
  deriving DecidableEq, Repr

inductive TokR
  | R0
  | R1
  | R11
  | R2
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L0  => [0]
    | .L1  => [1]
    | .L03 => [0, 1, 1, 1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R0  => [0]
    | .R1  => [1, 0]
    | .R11 => [1, 0, 1, 0]
    | .R2  => [1, 1, 0]
  sfx := fun _ => []
  stride
    | .R0  => 1
    | .R1  => 0
    | .R11 => 1
    | .R2  => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L0, _)] => false
  | [(.L1, _)] => true
  | [(.L03, _)] => true
  | (.L0, _) :: (t₂, d₂) :: rest =>
      t₂ != .L0 && !(t₂ == .L1 && d₂ == 2) && validL ((t₂, d₂) :: rest)
  | (.L1, _) :: (t₂, d₂) :: rest =>
      t₂ != .L1 && validL ((t₂, d₂) :: rest)
  | (.L03, _) :: (t₂, d₂) :: rest =>
      t₂ != .L03 && t₂ != .L1 && validL ((t₂, d₂) :: rest)

def validRInner : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R0, _)] => false
  | [(.R1, d)] => d == 0
  | [(.R11, _)] => true
  | [(.R2, _)] => true
  | (.R0, _) :: r₂ :: rest => r₂.1 != .R0 && validRInner (r₂ :: rest)
  | (.R1, d) :: r₂ :: rest => d == 0 && r₂.1 != .R1 && validRInner (r₂ :: rest)
  | (.R11, _) :: r₂ :: rest => r₂.1 != .R1 && r₂.1 != .R11 && validRInner (r₂ :: rest)
  | (.R2, _) :: r₂ :: rest => r₂.1 != .R2 && validRInner (r₂ :: rest)

def validR : List (TokR × ℕ) → Bool
  | (.R1, _) :: _ => false
  | R => validRInner R

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R

def decL0 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L0, d) :: rest

def decL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L1, d) :: rest

def decL03 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, rest => rest
  | d + 1, rest => (.L03, d) :: rest

def pushL03 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, (.L03, d) :: rest => (.L03, d + m + 1) :: rest
  | m + 1, L => (.L03, m) :: L

def pushL0_one : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L0, d) :: rest => (.L0, d + 1) :: rest
  | (.L1, 2) :: rest => pushL03 1 rest
  | r :: rest => (.L0, 0) :: r :: rest

def pushL1 : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | n + 1, (.L1, d) :: rest => (.L1, d + n + 1) :: rest
  | n + 1, L => (.L1, n) :: L

def pushL_10 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 1 (pushL0_one L)

def pushL_11 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 2 L

def pushL_110 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 2 (pushL0_one L)

def pushL_111 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 3 L

def pushL_1110 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 3 (pushL0_one L)

def pushL_1111 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 4 L

def pushL_11110 (L : List (TokL × ℕ)) : List (TokL × ℕ) := pushL1 4 (pushL0_one L)

def pushL3Rep : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, L => L
  | m + 1, L => (.L1, 2) :: pushL03 m (pushL0_one L)

def pushR0_two : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: rest => (.R0, d + 2) :: rest
  | r :: rest => (.R0, 1) :: r :: rest

def pushR11 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R11, d) :: rest => (.R11, d + k + 1) :: rest
  | rest => (.R11, k) :: rest

def pushR2_one : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R2, d) :: rest => (.R2, d + 1) :: rest
  | rest => (.R2, 0) :: rest

def pushR010Rep : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, R => R
  | m + 1, R => (.R0, 1) :: (.R1, 0) :: pushR010Rep m R

def mkSEP (L : List (TokL × ℕ)) : List (TokR × ℕ) → GLCState ListCounterMode TokL TokR
  | (.R1, _) :: rest => ⟨.mSEP1, L, rest⟩
  | R => ⟨.mSEP0, L, R⟩

def mkE1 (L : List (TokL × ℕ)) : List (TokR × ℕ) → GLCState ListCounterMode TokL TokR
  | (.R1, _) :: rest => ⟨.mE11, L, rest⟩
  | R => ⟨.mE10, L, R⟩

def popLZeroE1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  if has1 then ⟨.mSEP0, pushL_111 L1, R⟩ else ⟨.mC, L1, R⟩

def popLZeroF1 (has1 : Bool) (L1 : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    GLCState ListCounterMode TokL TokR :=
  if has1 then ⟨.mSEP0, pushL_1111 L1, R⟩ else ⟨.mC, pushL1 1 L1, R⟩

def stepMC (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mE10, pushL_111 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP1, pushL3Rep d (pushL_111 L), rest⟩
  | (.R0, 0) :: rest => some (mkSEP (pushL_11 L) rest)
  | (.R0, 1) :: rest => some (mkE1 (pushL_111 L) rest)
  | (.R0, d + 2) :: rest => some ⟨.mE10, pushL_111 L, (.R0, d) :: rest⟩
  | (.R2, 0) :: rest => some ⟨.mE10, pushL_11 L, pushR0_two rest⟩
  | (.R2, d + 1) :: rest => some ⟨.mE10, pushL_11 L, (.R0, 1) :: (.R2, d) :: rest⟩
  | (.R1, _) :: _ => none

def stepMSEP0 (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mE10, pushL_110 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP0, pushL3Rep (d + 1) L, rest⟩
  | (.R0, 0) :: (.R1, _) :: rest2 => some (mkSEP (pushL_110 L) rest2)
  | (.R0, 0) :: (.R11, d2) :: rest2 => some ⟨.mSEP1, pushL3Rep d2 (pushL_110 L), rest2⟩
  | (.R0, 0) :: (.R2, 0) :: rest2 => some ⟨.mE10, pushL_10 L, pushR0_two rest2⟩
  | (.R0, 0) :: (.R2, d2 + 1) :: rest2 => some ⟨.mE10, pushL_10 L, (.R0, 1) :: (.R2, d2) :: rest2⟩
  | (.R0, 1) :: rest => some (mkSEP (pushL_10 L) rest)
  | (.R0, 2) :: rest => some (mkE1 (pushL_110 L) rest)
  | (.R0, d + 3) :: rest => some ⟨.mE10, pushL_110 L, (.R0, d) :: rest⟩
  | (.R2, 0) :: [] => some ⟨.mE10, pushL_11110 L, []⟩
  | (.R2, 0) :: (.R1, _) :: rest2 => some (mkSEP (pushL_11110 L) rest2)
  | (.R2, 0) :: (.R11, d2) :: rest2 => some ⟨.mSEP1, pushL3Rep d2 (pushL_11110 L), rest2⟩
  | (.R2, 0) :: (.R0, 0) :: rest2 => some (mkSEP (pushL_1110 L) rest2)
  | (.R2, 0) :: (.R0, 1) :: rest2 => some (mkE1 (pushL_11110 L) rest2)
  | (.R2, 0) :: (.R0, d2 + 2) :: rest2 => some ⟨.mE10, pushL_11110 L, (.R0, d2) :: rest2⟩
  | (.R2, 1) :: rest => some ⟨.mE10, pushL_1110 L, pushR0_two rest⟩
  | (.R2, d + 2) :: rest => some ⟨.mE10, pushL_1110 L, (.R0, 1) :: (.R2, d) :: rest⟩
  | _ => none

def stepMSEP1 (L : List (TokL × ℕ)) :
    List (TokR × ℕ) → Option (GLCState ListCounterMode TokL TokR)
  | [] => some ⟨.mE10, pushL_1110 L, []⟩
  | (.R11, d) :: rest => some ⟨.mSEP1, pushL3Rep (d + 1) L, rest⟩
  | (.R0, 0) :: rest => some (mkSEP (pushL_110 L) rest)
  | (.R0, 1) :: rest => some (mkE1 (pushL_1110 L) rest)
  | (.R0, d + 2) :: rest => some ⟨.mE10, pushL_1110 L, (.R0, d) :: rest⟩
  | (.R2, 0) :: rest => some ⟨.mE10, pushL_110 L, pushR0_two rest⟩
  | (.R2, d + 1) :: rest => some ⟨.mE10, pushL_110 L, (.R0, 1) :: (.R2, d) :: rest⟩
  | (.R1, _) :: _ => none

def sweepE1_1110 (has1 : Bool) (d_l03 : ℕ) (rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let m_out := if has1 then ListCounterMode.mE11 else ListCounterMode.mE10
  let R_out := pushR11 (d_l03 + 1) R
  match rest with
  | [] => some ⟨m_out, [], R_out⟩
  | (.L0, 0) :: rest2 => some ⟨m_out, rest2, R_out⟩
  | (.L0, 1) :: rest2 => some ⟨m_out, (.L0, 0) :: rest2, R_out⟩
  | (.L0, r0 + 2) :: rest2 => some (popLZeroE1 has1 ((.L0, r0) :: rest2) R_out)
  | _ => none

def stepE1_L1_2_tail (has1 : Bool) (tail : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let m_out := if has1 then ListCounterMode.mE11 else ListCounterMode.mE10
  match tail with
  | [] => some ⟨m_out, [], pushR11 0 R⟩
  | (.L0, 0) :: rest => some ⟨m_out, rest, pushR11 0 R⟩
  | (.L0, 1) :: rest => some ⟨m_out, (.L0, 0) :: rest, pushR11 0 R⟩
  | (.L0, d + 2) :: rest => some (popLZeroE1 has1 ((.L0, d) :: rest) (pushR11 0 R))
  | (.L03, d) :: rest => sweepE1_1110 has1 d rest R
  | (.L1, _) :: _ => none

def stepF1_L1_2_tail (has1 : Bool) (tail : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let R_ext := if has1 then (.R1, 0) :: R else R
  let R1 := pushR2_one R_ext
  match tail with
  | [] => some ⟨.mE11, [], R1⟩
  | (.L0, 0) :: rest => some ⟨.mE11, rest, R1⟩
  | (.L0, 1) :: rest => some ⟨.mE11, (.L0, 0) :: rest, R1⟩
  | (.L0, d + 2) :: rest => some (popLZeroE1 true ((.L0, d) :: rest) R1)
  | (.L03, 0) :: rest => stepE1_L1_2_tail true rest R1
  | (.L03, d + 1) :: rest => sweepE1_1110 true d rest R1
  | (.L1, _) :: _ => none

def stepE1_L1_one (has1 : Bool) (rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match rest with
  | [] => some (if has1 then ⟨.mF10, [], pushR11 0 R⟩ else ⟨.mF11, [], R⟩)
  | (.L0, 0) :: rest2 =>
      some (if has1 then ⟨.mF10, rest2, pushR11 0 R⟩ else ⟨.mF11, rest2, R⟩)
  | (.L0, 1) :: rest2 =>
      some (if has1 then ⟨.mF10, (.L0, 0) :: rest2, pushR11 0 R⟩
            else ⟨.mF11, (.L0, 0) :: rest2, R⟩)
  | (.L0, d2 + 2) :: rest2 =>
      some (if has1 then popLZeroF1 false ((.L0, d2) :: rest2) (pushR11 0 R)
            else popLZeroF1 true ((.L0, d2) :: rest2) R)
  | (.L03, d2) :: rest2 =>
      let tail := decL03 d2 rest2
      if has1 then stepF1_L1_2_tail false tail (pushR11 0 R)
      else stepF1_L1_2_tail true tail R
  | (.L1, _) :: _ => none

def stepE1_L1_ge1 (has1 : Bool) (d : ℕ) (rest : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match d with
  | 0 => stepE1_L1_one has1 rest R
  | 1 => stepE1_L1_2_tail has1 rest R
  | e + 2 =>
      some ⟨if has1 then .mSEP1 else .mSEP0, pushL_1110 (decL1 e rest), R⟩

def stepME1 (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match L with
  | [] => some (popLZeroE1 has1 [] R)
  | (.L0, d) :: rest => some (popLZeroE1 has1 (decL0 d rest) R)
  | (.L03, d) :: rest => some (popLZeroE1 has1 ((.L1, 2) :: decL03 d rest) R)
  | (.L1, d + 1) :: rest => stepE1_L1_ge1 has1 d rest R
  | (.L1, 0) :: rest =>
      let nR := if has1 then (.R0, 0) :: pushR11 0 R else (.R0, 0) :: (.R1, 0) :: R
      match rest with
      | (.L0, 0) :: (.L1, 0) :: rest3 => some ⟨.mE10, rest3, nR⟩
      | (.L0, 0) :: (.L1, 1) :: rest3 => some ⟨.mE10, (.L1, 0) :: rest3, nR⟩
      | (.L0, 0) :: (.L1, e + 2) :: rest3 => stepE1_L1_ge1 false e rest3 nR
      | (.L03, 0) :: [] => some ⟨.mF11, [], nR⟩
      | (.L03, 0) :: (.L0, 0) :: rest3 => some ⟨.mF11, rest3, nR⟩
      | (.L03, 0) :: (.L0, 1) :: rest3 => some ⟨.mF11, (.L0, 0) :: rest3, nR⟩
      | (.L03, 0) :: (.L0, r0 + 2) :: rest3 => some (popLZeroF1 true ((.L0, r0) :: rest3) nR)
      | (.L03, e + 1) :: rest2 => stepF1_L1_2_tail true (decL03 e rest2) nR
      | _ => none

def stepMF1 (has1 : Bool) (L : List (TokL × ℕ)) (R : List (TokR × ℕ)) :
    Option (GLCState ListCounterMode TokL TokR) :=
  let R_ext := if has1 then (.R1, 0) :: R else R
  match L with
  | [] => some (popLZeroF1 has1 [] R)
  | (.L0, d) :: rest => some (popLZeroF1 has1 (decL0 d rest) R)
  | (.L03, d) :: rest => some (popLZeroF1 has1 ((.L1, 2) :: decL03 d rest) R)
  | (.L1, 0) :: rest =>
      let nR := (.R0, 0) :: pushR2_one R_ext
      match rest with
      | (.L0, 0) :: (.L1, 0) :: rest3 => some ⟨.mE10, rest3, nR⟩
      | (.L0, 0) :: (.L1, 1) :: rest3 => some ⟨.mE10, (.L1, 0) :: rest3, nR⟩
      | (.L0, 0) :: (.L1, e + 2) :: rest3 => stepE1_L1_ge1 false e rest3 nR
      | (.L03, d2) :: rest2 => stepE1_L1_one false (decL03 d2 rest2) nR
      | _ => none
  | (.L1, 1) :: rest =>
      let R1 := pushR2_one R_ext
      match rest with
      | [] => some ⟨.mF10, [], R1⟩
      | (.L0, 0) :: rest2 => some ⟨.mF10, rest2, R1⟩
      | (.L0, d2 + 1) :: rest2 => some ⟨.mC, pushL1 1 (decL0 d2 rest2), R1⟩
      | (.L03, d2) :: rest2 => stepF1_L1_2_tail false (decL03 d2 rest2) R1
      | (.L1, _) :: _ => none
  | (.L1, 2) :: rest => stepF1_L1_2_tail has1 rest R
  | (.L1, d + 3) :: rest =>
      let nR0 := if has1 then (.R0, 1) :: (.R1, 0) :: R else pushR0_two R
      some ⟨.mF11, decL1 (d % 4) rest, pushR010Rep (d / 4) nR0⟩

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mSEP0 => stepMSEP0 s.L s.R
  | .mSEP1 => stepMSEP1 s.L s.R
  | .mC    => stepMC s.L s.R
  | .mE10  => stepME1 false s.L s.R
  | .mE11  => stepME1 true s.L s.R
  | .mF10  => stepMF1 false s.L s.R
  | .mF11  => stepMF1 true s.L s.R

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mE10, [(.L1, 1)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def modePfxL : ListCounterMode → List (Fin 2)
  | .mSEP0 => [0]
  | .mSEP1 => [0]
  | .mC    => [1, 1, 1]
  | .mE10  => [1]
  | .mE11  => [1]
  | .mF10  => [0]
  | .mF11  => [0]

def modePfxR : ListCounterMode → List (Fin 2)
  | .mSEP0 => [0]
  | .mSEP1 => [0, 1, 0]
  | .mC    => []
  | .mE10  => [0]
  | .mE11  => [0, 1, 0]
  | .mF10  => [1, 0]
  | .mF11  => [1, 0, 1, 0]

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encCounterHalf specL s.L
  let r := encCounterHalf specR s.R
  match s.mode with
  | .mSEP0 => (modePfxL .mSEP0 +> l) {{0}}> (modePfxR .mSEP0 +> r)
  | .mSEP1 => (modePfxL .mSEP1 +> l) {{0}}> (modePfxR .mSEP1 +> r)
  | .mC    => (modePfxL .mC    +> l) {{2}}> (modePfxR .mC    +> r)
  | .mE10  => (modePfxL .mE10  +> l) <{{4}} (modePfxR .mE10  +> r)
  | .mE11  => (modePfxL .mE11  +> l) <{{4}} (modePfxR .mE11  +> r)
  | .mF10  => (modePfxL .mF10  +> l) <{{5}} (modePfxR .mF10  +> r)
  | .mF11  => (modePfxL .mF11  +> l) <{{5}} (modePfxR .mF11  +> r)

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

/-
Runnable copy of DeepMind's macro steps for 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_HHH0LD/PriorGuarded.lean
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
  | mBL
  | mDL
  | mER
  deriving DecidableEq, Repr

inductive TokL
  | L001
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R001
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .L001 => [0, 0, 1]
    | .L0 => [0]
    | .L1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .R001 => [0, 0, 1]
    | .R0 => [0]
    | .R1 => [1]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.L001, _)] => true
  | [(.L1, _)] => true
  | [(.L0, _)] => false
  | (.L001, _) :: (.L001, _) :: _ => false
  | (.L001, _) :: (t₂, d₂) :: rest => validL ((t₂, d₂) :: rest)
  | (.L1, _) :: (.L1, _) :: _ => false
  | (.L1, _) :: (t₂, d₂) :: rest => validL ((t₂, d₂) :: rest)
  | (.L0, _) :: (.L0, _) :: _ => false
  | (.L0, d₁) :: (.L1, d₂) :: rest => decide (d₁ = 0) && validL ((.L1, d₂) :: rest)
  | (.L0, _) :: (.L001, d₂) :: rest => validL ((.L001, d₂) :: rest)

def validR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.R001, _)] => true
  | [(.R1, _)] => true
  | [(.R0, _)] => false
  | (.R001, _) :: (.R001, _) :: _ => false
  | (.R001, _) :: (t₂, d₂) :: rest => validR ((t₂, d₂) :: rest)
  | (.R1, _) :: (.R1, _) :: _ => false
  | (.R1, _) :: (t₂, d₂) :: rest => validR ((t₂, d₂) :: rest)
  | (.R0, _) :: (.R0, _) :: _ => false
  | (.R0, d₁) :: (.R1, d₂) :: rest => decide (d₁ = 0) && validR ((.R1, d₂) :: rest)
  | (.R0, _) :: (.R001, d₂) :: rest => validR ((.R001, d₂) :: rest)

def rKeyTrans : Fin 4 → Fin 2 → Fin 4
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 3
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨2, _⟩, ⟨0, _⟩ => 3
  | ⟨2, _⟩, ⟨1, _⟩ => 2
  | ⟨3, _⟩, ⟨0, _⟩ => 3
  | ⟨3, _⟩, ⟨1, _⟩ => 2

def dfaTrans : Fin 13 → Fin 2 → Fin 13
  | ⟨0, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨1, _⟩ => 1
  | ⟨1, _⟩, ⟨0, _⟩ => 2
  | ⟨1, _⟩, ⟨1, _⟩ => 3
  | ⟨2, _⟩, ⟨0, _⟩ => 4
  | ⟨2, _⟩, ⟨1, _⟩ => 5
  | ⟨3, _⟩, ⟨0, _⟩ => 6
  | ⟨3, _⟩, ⟨1, _⟩ => 7
  | ⟨4, _⟩, ⟨0, _⟩ => 4
  | ⟨4, _⟩, ⟨1, _⟩ => 1
  | ⟨5, _⟩, ⟨0, _⟩ => 8
  | ⟨5, _⟩, ⟨1, _⟩ => 9
  | ⟨6, _⟩, ⟨0, _⟩ => 10
  | ⟨6, _⟩, ⟨1, _⟩ => 11
  | ⟨7, _⟩, ⟨0, _⟩ => 6
  | ⟨7, _⟩, ⟨1, _⟩ => 12
  | ⟨8, _⟩, ⟨0, _⟩ => 4
  | ⟨8, _⟩, ⟨1, _⟩ => 9
  | ⟨9, _⟩, ⟨0, _⟩ => 10
  | ⟨9, _⟩, ⟨1, _⟩ => 10
  | ⟨10, _⟩, ⟨0, _⟩ => 10
  | ⟨10, _⟩, ⟨1, _⟩ => 10
  | ⟨11, _⟩, ⟨0, _⟩ => 8
  | ⟨11, _⟩, ⟨1, _⟩ => 9
  | ⟨12, _⟩, ⟨0, _⟩ => 6
  | ⟨12, _⟩, ⟨1, _⟩ => 7

def dfaPush001 (s : Fin 13) : Fin 13 :=
  dfaTrans (dfaTrans (dfaTrans s 1) 0) 0

def rKeyR : List (TokR × ℕ) → Fin 4
  | [] => 0
  | (.R001, _) :: _ => 3
  | (.R0, _) :: rest => rKeyTrans (rKeyR rest) 0
  | (.R1, 0) :: rest => rKeyTrans (rKeyR rest) 1
  | (.R1, _ + 1) :: _ => 2

def dfaFoldL : List (TokL × ℕ) → Fin 13
  | [] => 0
  | (.L001, _) :: rest => dfaPush001 (dfaFoldL rest)
  | (.L0, 0) :: rest => dfaTrans (dfaFoldL rest) 0
  | (.L0, _ + 1) :: rest => dfaTrans (dfaTrans (dfaFoldL rest) 0) 0
  | (.L1, 0) :: rest => dfaTrans (dfaFoldL rest) 1
  | (.L1, 1) :: rest => dfaTrans (dfaTrans (dfaFoldL rest) 1) 1
  | (.L1, d' + 2) :: rest =>
      let s3 := dfaTrans (dfaTrans (dfaTrans (dfaFoldL rest) 1) 1) 1
      if d' % 2 == 0 then s3 else dfaTrans s3 1

def dfaMask : Bool → Fin 6 → Fin 4 → ℕ
  | false, ⟨0, _⟩, ⟨0, _⟩ => 4511
  | false, ⟨0, _⟩, ⟨3, _⟩ => 4511
  | false, ⟨1, _⟩, ⟨1, _⟩ => 2082
  | false, ⟨1, _⟩, ⟨2, _⟩ => 6655
  | false, ⟨2, _⟩, ⟨1, _⟩ => 682
  | false, ⟨2, _⟩, ⟨2, _⟩ => 7103
  | false, ⟨3, _⟩, ⟨0, _⟩ => 4319
  | false, ⟨3, _⟩, ⟨3, _⟩ => 4319
  | false, ⟨5, _⟩, ⟨0, _⟩ => 6331
  | false, ⟨5, _⟩, ⟨3, _⟩ => 6331
  | true, ⟨0, _⟩, ⟨0, _⟩ => 4105
  | true, ⟨0, _⟩, ⟨1, _⟩ => 6186
  | true, ⟨0, _⟩, ⟨2, _⟩ => 6314
  | true, ⟨0, _⟩, ⟨3, _⟩ => 4104
  | true, ⟨1, _⟩, ⟨0, _⟩ => 682
  | true, ⟨1, _⟩, ⟨1, _⟩ => 130
  | true, ⟨1, _⟩, ⟨2, _⟩ => 130
  | true, ⟨1, _⟩, ⟨3, _⟩ => 682
  | true, ⟨2, _⟩, _ => 2082
  | true, ⟨3, _⟩, ⟨2, _⟩ => 277
  | true, ⟨3, _⟩, _ => 260
  | true, ⟨4, _⟩, ⟨0, _⟩ => 85
  | true, ⟨4, _⟩, ⟨1, _⟩ => 17
  | true, ⟨4, _⟩, ⟨2, _⟩ => 17
  | true, ⟨4, _⟩, ⟨3, _⟩ => 85
  | _, _, _ => 0

def dfaAccMode : ListCounterMode → Fin 4 → Fin 13 → Bool
  | .mAR, r, l => (dfaMask true 0 r).testBit (dfaTrans l 1).val
  | .mBL, r, l => (dfaMask false 1 r).testBit l.val
  | .mDL, r, l => (dfaMask false 3 r).testBit l.val
  | .mER, r, l => (dfaMask true 4 r).testBit l.val

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.L && validR s.R && dfaAccMode s.mode (rKeyR s.R) (dfaFoldL s.L)

def decTokL (t : TokL) (d : ℕ) (rest : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def decTokR (t : TokR) (d : ℕ) (rest : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match d with
  | 0 => rest
  | d' + 1 => (t, d') :: rest

def push1L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | xs => (.L1, k) :: xs

def push1R (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | xs => (.R1, k) :: xs

def push001L (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L001, d) :: rest => (.L001, d + k + 1) :: rest
  | xs => (.L001, k) :: xs

def push001R (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R001, d) :: rest => (.R001, d + k + 1) :: rest
  | xs => (.R001, k) :: xs

def push0L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.L1, d) :: rest => (.L0, 0) :: (.L1, d) :: rest
  | (.L001, d) :: rest => (.L0, 0) :: (.L001, d) :: rest
  | (.L0, d) :: (.L001, d₂) :: rest => (.L0, d + 1) :: (.L001, d₂) :: rest
  | (.L0, 0) :: (.L1, 0) :: rest => push001L 0 rest
  | (.L0, 0) :: (.L1, d₂ + 1) :: rest => (.L001, 0) :: (.L1, d₂) :: rest
  | xs => xs

def push00R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: (.R001, d₂) :: rest => (.R0, d + 2) :: (.R001, d₂) :: rest
  | (.R0, 0) :: (.R1, 0) :: rest => (.R0, 0) :: push001R 0 rest
  | (.R0, 0) :: (.R1, d₂ + 1) :: rest => (.R0, 0) :: (.R001, 0) :: (.R1, d₂) :: rest
  | (.R001, d) :: rest => (.R0, 1) :: (.R001, d) :: rest
  | (.R1, 0) :: rest => push001R 0 rest
  | (.R1, d + 1) :: rest => (.R001, 0) :: (.R1, d) :: rest
  | xs => xs

def push000R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, d) :: (.R001, d₂) :: rest => (.R0, d + 3) :: (.R001, d₂) :: rest
  | (.R0, 0) :: (.R1, 0) :: rest => (.R0, 1) :: push001R 0 rest
  | (.R0, 0) :: (.R1, d₂ + 1) :: rest => (.R0, 1) :: (.R001, 0) :: (.R1, d₂) :: rest
  | (.R001, d) :: rest => (.R0, 2) :: (.R001, d) :: rest
  | (.R1, 0) :: rest => (.R0, 0) :: push001R 0 rest
  | (.R1, d + 1) :: rest => (.R0, 0) :: (.R001, 0) :: (.R1, d) :: rest
  | xs => xs

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
      match s.R with
      | [] => some ⟨.mBL, push1L 0 s.L, [(.R1, 1)]⟩
      | (.R1, d) :: Rt => some ⟨.mDL, s.L, push00R (decTokR .R1 d Rt)⟩
      | (.R001, d) :: Rt => some ⟨.mBL, push1L 0 s.L, push1R 2 (decTokR .R001 d Rt)⟩
      | (.R0, d' + 1) :: Rt => some ⟨.mBL, push1L 0 s.L, push1R 1 (decTokR .R0 d' Rt)⟩
      | (.R0, 0) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩
      | (.R0, 0) :: (.R1, 0) :: Rt₂ => some ⟨.mAR, push1L 1 s.L, Rt₂⟩
      | (.R0, 0) :: (.R1, d₂' + 1) :: Rt₂ =>
          some ⟨.mDL, push1L 1 s.L, push00R (decTokR .R1 d₂' Rt₂)⟩
      | _ => none
  | .mBL =>
      match s.L with
      | [] => some ⟨.mER, [], s.R⟩
      | (.L1, d) :: Lt => some ⟨.mAR, decTokL .L1 d Lt, s.R⟩
      | (.L001, d) :: Lt => some ⟨.mER, (.L001, d) :: Lt, s.R⟩
      | (.L0, d' + 1) :: Lt => some ⟨.mER, (.L0, d' + 1) :: Lt, s.R⟩
      | (.L0, 0) :: (.L001, d₂) :: Lt₂ => some ⟨.mER, (.L0, 0) :: (.L001, d₂) :: Lt₂, s.R⟩
      | (.L0, 0) :: (.L1, 0) :: Lt₂ => some ⟨.mBL, Lt₂, push1R 1 s.R⟩
      | (.L0, 0) :: (.L1, d₂' + 1) :: Lt₂ =>
          some ⟨.mAR, decTokL .L1 d₂' Lt₂, push1R 1 s.R⟩
      | _ => none
  | .mDL =>
      match s.L with
      | [] => some ⟨.mBL, [], push1R 1 s.R⟩
      | (.L001, d) :: Lt => some ⟨.mDL, Lt, push001R d s.R⟩
      | (.L1, d) :: Lt => some ⟨.mER, push0L (decTokL .L1 d Lt), s.R⟩
      | (.L0, 1) :: Lt => some ⟨.mBL, Lt, push1R 1 s.R⟩
      | (.L0, d' + 2) :: Lt => some ⟨.mER, (.L0, d') :: Lt, push1R 1 s.R⟩
      | (.L0, 0) :: (.L001, 0) :: Lt₂ =>
          some ⟨.mBL, (.L0, 0) :: push1L 0 Lt₂, push1R 1 s.R⟩
      | (.L0, 0) :: (.L001, d₂' + 1) :: Lt₂ =>
          some ⟨.mER, (.L001, d₂') :: Lt₂, push1R 3 s.R⟩
      | (.L0, 0) :: (.L1, 0) :: _ => none
      | (.L0, 0) :: (.L1, 1) :: Lt₂ => some ⟨.mDL, Lt₂, push000R s.R⟩
      | (.L0, 0) :: (.L1, d₂' + 2) :: Lt₂ =>
          match s.R with
          | [] => some ⟨.mAR, push0L (decTokL .L1 d₂' Lt₂), [(.R1, 1)]⟩
          | r :: Rs => some ⟨.mER, push0L (decTokL .L1 d₂' Lt₂), push000R (r :: Rs)⟩
      | _ => none
  | .mER =>
      match s.R with
      | [] => some ⟨.mBL, push1L 0 s.L, [(.R1, 1)]⟩
      | (.R001, d) :: Rt => some ⟨.mER, push001L d s.L, Rt⟩
      | (.R1, 0) :: [] => some ⟨.mBL, s.L, [(.R1, 1)]⟩
      | (.R1, 0) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, s.L, (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩
      | (.R1, 0) :: (.R0, d₂) :: Rt₂ =>
          some ⟨.mBL, s.L, push1R 1 (decTokR .R0 d₂ Rt₂)⟩
      | (.R1, 1) :: Rt => some ⟨.mAR, push1L 0 s.L, Rt⟩
      | (.R1, d' + 2) :: Rt => some ⟨.mDL, push1L 0 s.L, push00R (decTokR .R1 d' Rt)⟩
      | (.R0, 1) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, (.R1, 1) :: (.R0, 0) :: push1R 0 (decTokR .R001 d₂ Rt₂)⟩
      | (.R0, d' + 2) :: Rt =>
          some ⟨.mBL, push1L 0 s.L, push1R 1 (decTokR .R0 d' Rt)⟩
      | (.R0, 0) :: (.R1, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, push1R 0 (decTokR .R1 d₂ Rt₂)⟩
      | (.R0, 0) :: (.R001, d₂) :: Rt₂ =>
          some ⟨.mBL, push1L 0 s.L, push1R 2 (decTokR .R001 d₂ Rt₂)⟩
      | _ => none

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBL, [], [(.R1, 1)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mAR => ((1 : Fin 2) >> encCounterHalf specL s.L) {{0}}> encCounterHalf specR s.R
  | .mBL => encCounterHalf specL s.L <{{1}} encCounterHalf specR s.R
  | .mDL => encCounterHalf specL s.L <{{3}} encCounterHalf specR s.R
  | .mER => encCounterHalf specL s.L {{4}}> encCounterHalf specR s.R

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

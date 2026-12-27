/-
Runnable copy of DeepMind's macro steps for 1RB1RD_1LC0RF_0LA0RA_1LE1RA_---1LB_0RA0LD.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1RD_1LC0RF_0LA0RA_1LE1RA_HHH1LB_0RA0LD/PriorGuarded.lean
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
  | mBL
  | mAR
  deriving DecidableEq, Repr

inductive TokR
  | RV
  | R01
  | R1
  | R0
  deriving DecidableEq, Repr

inductive TokL
  | LW
  | L1
  | L0
  deriving DecidableEq, Repr

def specR : CounterRecordSpec (Fin 2) TokR where
  delim := fun _ => []
  body
    | .RV => [0, 1, 0, 1, 1, 1, 1]
    | .R01 => [0, 1]
    | .R1 => [1]
    | .R0 => [0]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def specL : CounterRecordSpec (Fin 2) TokL where
  delim := fun _ => []
  body
    | .LW => [0, 0, 1, 1, 1, 1, 1]
    | .L1 => [1]
    | .L0 => [0]
  sfx := fun _ => []
  stride := fun _ => 1
  offset := fun _ => 1

def validL : List (TokR × ℕ) → Bool
  | [] => true
  | (t, d) :: rest =>
      match t with
      | .RV => (match rest with | (.RV, _) :: _ => false | _ => true) && validL rest
      | .R01 =>
          (match rest with
           | (.R01, _) :: _ => false
           | (.R1, m) :: _ => decide (d = 0 ∨ m < 2)
           | _ => true) && validL rest
      | .R1 => (match rest with | (.R1, _) :: _ => false | _ => true) && validL rest
      | .R0 =>
          !rest.isEmpty &&
          (match rest with
           | (.R0, _) :: _ => false
           | (.R1, _) :: _ => false
           | _ => true) && validL rest

def validR : List (TokL × ℕ) → Bool
  | [] => true
  | (t, d) :: rest =>
      match t with
      | .LW => (match rest with | (.LW, _) :: _ => false | _ => true) && validR rest
      | .L1 => (match rest with | (.L1, _) :: _ => false | _ => true) && validR rest
      | .L0 =>
          !rest.isEmpty &&
          (match rest with
           | (.L0, _) :: _ => false
           | (.L1, m) :: _ => decide (d = 0 ∨ m < 4)
           | _ => true) && validR rest

def keyPush0 : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 20
  | 3 => 8
  | 4 => 14
  | 5 => 16
  | 6 => 19
  | 7 => 11
  | 8 => 21
  | 9 => 18
  | 10 => 19
  | 11 => 22
  | 12 => 11
  | 13 => 11
  | 14 => 22
  | 15 => 18
  | 16 => 23
  | 17 => 18
  | 18 => 23
  | 19 => 22
  | 20 => 28
  | 21 => 29
  | 22 => 29
  | 23 => 29
  | 24 => 27
  | 25 => 27
  | 26 => 19
  | 27 => 23
  | 28 => 31
  | 29 => 31
  | 30 => 27
  | 31 => 31
  | _ => 0

def keyPush1 : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 4
  | 4 => 12
  | 5 => 6
  | 6 => 7
  | 7 => 13
  | 8 => 9
  | 9 => 10
  | 10 => 7
  | 11 => 15
  | 12 => 13
  | 13 => 13
  | 14 => 15
  | 15 => 10
  | 16 => 17
  | 17 => 10
  | 18 => 17
  | 19 => 15
  | 20 => 24
  | 21 => 25
  | 22 => 25
  | 23 => 25
  | 24 => 26
  | 25 => 26
  | 26 => 7
  | 27 => 17
  | 28 => 30
  | 29 => 30
  | 30 => 26
  | 31 => 30
  | _ => 0

def keyPush0n (d x : ℕ) : ℕ :=
  match d with
  | 0 => keyPush0 x
  | 1 => keyPush0 (keyPush0 x)
  | 2 => keyPush0 (keyPush0 (keyPush0 x))
  | _ => if x == 0 then 0 else 31

def keyPush1n (d x : ℕ) : ℕ :=
  match d with
  | 0 => keyPush1 x
  | 1 => keyPush1 (keyPush1 x)
  | 2 => keyPush1 (keyPush1 (keyPush1 x))
  | 3 => keyPush1 (keyPush1 (keyPush1 (keyPush1 x)))
  | _ => 13

def keyPush01n (d x : ℕ) : ℕ :=
  match d with
  | 0 => keyPush0 (keyPush1 x)
  | 1 => keyPush0 (keyPush1 (keyPush0 (keyPush1 x)))
  | _ => 18

def lKey : List (TokR × ℕ) → ℕ
  | [] => 0
  | (.RV, _) :: _ => 18
  | (.R01, d) :: rest => keyPush01n d (lKey rest)
  | (.R1, d) :: rest => keyPush1n d (lKey rest)
  | (.R0, d) :: rest => keyPush0n d (lKey rest)

def dfaAcc : ℕ → Bool
  | 3 | 7 | 10 | 12 | 18 | 19 | 24 | 28 | 31 | 32 | 34 | 37 | 40 => true
  | _ => false

def dfaNxt0 : ℕ → ℕ
  | 0 => 13
  | 1 => 15
  | 2 => 17
  | 3 => 18
  | 4 => 15
  | 5 => 21
  | 6 => 21
  | 7 => 24
  | 8 => 17
  | 9 => 15
  | 10 => 18
  | 11 => 27
  | 12 => 28
  | 13 => 29
  | 14 => 30
  | 15 => 29
  | 16 => 30
  | 17 => 29
  | 18 => 28
  | 19 => 28
  | 20 => 15
  | 21 => 33
  | 22 => 30
  | 23 => 30
  | 24 => 34
  | 25 => 30
  | 26 => 30
  | 27 => 29
  | 28 => 34
  | 29 => 33
  | 30 => 30
  | 31 => 24
  | 32 => 18
  | 33 => 30
  | 34 => 37
  | 35 => 15
  | 36 => 15
  | 37 => 40
  | 38 => 15
  | 39 => 27
  | 40 => 40
  | _ => 30

def dfaNxt1 : ℕ → ℕ
  | 0 => 14
  | 1 => 16
  | 2 => 16
  | 3 => 19
  | 4 => 20
  | 5 => 22
  | 6 => 23
  | 7 => 25
  | 8 => 26
  | 9 => 26
  | 10 => 26
  | 11 => 26
  | 12 => 26
  | 13 => 22
  | 14 => 8
  | 15 => 23
  | 16 => 10
  | 17 => 31
  | 18 => 18
  | 19 => 32
  | 20 => 32
  | 21 => 30
  | 22 => 7
  | 23 => 9
  | 24 => 23
  | 25 => 11
  | 26 => 12
  | 27 => 35
  | 28 => 35
  | 29 => 6
  | 30 => 30
  | 31 => 36
  | 32 => 18
  | 33 => 6
  | 34 => 6
  | 35 => 38
  | 36 => 39
  | 37 => 6
  | 38 => 18
  | 39 => 18
  | 40 => 30
  | _ => 30

def dfaStepW : ℕ → ℕ
  | 0 => 12
  | 1 => 12
  | 2 => 12
  | 3 => 18
  | 4 => 12
  | 5 => 12
  | 6 => 12
  | 7 => 12
  | 8 => 12
  | 9 => 12
  | 10 => 18
  | 11 => 12
  | 12 => 12
  | 13 => 12
  | 14 => 30
  | 15 => 12
  | 16 => 30
  | 17 => 12
  | 18 => 12
  | 19 => 12
  | 20 => 12
  | 21 => 30
  | 22 => 30
  | 23 => 30
  | 24 => 12
  | 25 => 30
  | 26 => 30
  | 27 => 12
  | 28 => 12
  | 29 => 30
  | 30 => 30
  | 31 => 12
  | 32 => 18
  | 33 => 30
  | 34 => 30
  | 35 => 12
  | 36 => 12
  | 37 => 30
  | 38 => 12
  | 39 => 12
  | 40 => 30
  | _ => 30

def rootADir : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 1
  | 4 => 4
  | 5 => 1
  | 6 => 4
  | 7 => 4
  | 8 => 3
  | 9 => 1
  | 10 => 4
  | 11 => 3
  | 12 => 4
  | 13 => 4
  | 14 => 3
  | 15 => 1
  | 16 => 3
  | 17 => 1
  | 18 => 3
  | 19 => 3
  | 20 => 1
  | 21 => 1
  | 22 => 1
  | 23 => 1
  | 24 => 1
  | 25 => 1
  | 26 => 4
  | 27 => 3
  | 28 => 1
  | 29 => 1
  | 30 => 1
  | 31 => 1
  | _ => 30

def rootCDir : ℕ → ℕ
  | 0 => 5
  | 1 => 0
  | 2 => 6
  | 3 => 7
  | 4 => 8
  | 5 => 1
  | 6 => 9
  | 7 => 10
  | 8 => 6
  | 9 => 1
  | 10 => 9
  | 11 => 6
  | 12 => 11
  | 13 => 12
  | 14 => 6
  | 15 => 1
  | 16 => 6
  | 17 => 1
  | 18 => 6
  | 19 => 6
  | 20 => 6
  | 21 => 6
  | 22 => 6
  | 23 => 6
  | 24 => 1
  | 25 => 1
  | 26 => 9
  | 27 => 6
  | 28 => 6
  | 29 => 6
  | 30 => 1
  | 31 => 6
  | _ => 30

def dfaStep0n (d q : ℕ) : ℕ :=
  match d with
  | 0 => dfaNxt0 q
  | 1 => dfaNxt0 (dfaNxt0 q)
  | 2 => dfaNxt0 (dfaNxt0 (dfaNxt0 q))
  | 3 => dfaNxt0 (dfaNxt0 (dfaNxt0 (dfaNxt0 q)))
  | _ => dfaNxt0 (dfaNxt0 (dfaNxt0 (dfaNxt0 (dfaNxt0 q))))

def dfaStep1n (d q : ℕ) : ℕ :=
  match d with
  | 0 => dfaNxt1 q
  | 1 => dfaNxt1 (dfaNxt1 q)
  | 2 => dfaNxt1 (dfaNxt1 (dfaNxt1 q))
  | 3 => dfaNxt1 (dfaNxt1 (dfaNxt1 (dfaNxt1 q)))
  | _ =>
      let q5 := dfaNxt1 (dfaNxt1 (dfaNxt1 (dfaNxt1 (dfaNxt1 q))))
      if (d + 1) % 2 == 1 then q5 else dfaNxt1 q5

def rootDFA (m : ListCounterMode) (L : List (TokR × ℕ)) : ℕ :=
  match m with
  | .mBL => rootADir (lKey L)
  | .mAR => rootCDir (lKey L)

def runRDFA (q : ℕ) : List (TokL × ℕ) → ℕ
  | [] => q
  | (t, d) :: rest =>
      let q' := match t with
        | .LW => if d == 0 then dfaStepW q else dfaStepW (dfaStepW q)
        | .L1 => dfaStep1n d q
        | .L0 => dfaStep0n d q
      runRDFA q' rest

def pushLV (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.RV, d) :: rest => (.RV, d + k + 1) :: rest
  | L => (.RV, k) :: L

def pushL1n (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | (.R1, d) :: rest => (.R1, d + k + 1) :: rest
  | L => (.R1, k) :: L

def pushL01 (k : ℕ) : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => [(.R01, k)]
  | (t, d) :: rest =>
      match t with
      | .R01 =>
          match d, rest with
          | 0, (.R1, m + 2) :: tail =>
              let lv := pushLV 0 (match m with | 0 => tail | m' + 1 => (.R1, m') :: tail)
              match k with | 0 => lv | k' + 1 => (.R01, k') :: lv
          | _, _ => (.R01, d + k + 1) :: rest
      | .R1 =>
          match d, k with
          | m + 2, 1 => pushLV 0 (match m with | 0 => rest | m' + 1 => (.R1, m') :: rest)
          | m + 2, k' + 2 => (.R01, k') :: pushLV 0 (match m with | 0 => rest | m' + 1 => (.R1, m') :: rest)
          | _, _ => (.R01, k) :: (.R1, d) :: rest
      | .RV => (.R01, k) :: (.RV, d) :: rest
      | .R0 => (.R01, k) :: (.R0, d) :: rest

def pushL0 : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (t, d) :: rest =>
      match t with
      | .R0 => (.R0, d + 1) :: rest
      | .R1 => match d with | 0 => pushL01 0 rest | d' + 1 => pushL01 0 ((.R1, d') :: rest)
      | .R01 => (.R0, 0) :: (.R01, d) :: rest
      | .RV => (.R0, 0) :: (.RV, d) :: rest

def pushL_101111 (L : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushL1n 0 (pushL0 (pushL1n 3 L))

def pushL_011 (L : List (TokR × ℕ)) : List (TokR × ℕ) :=
  pushL0 (pushL1n 1 L)

def popL0_tail : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.R0, 0) :: rest => rest
  | (.R0, d + 1) :: rest => (.R0, d) :: rest
  | (.R01, 0) :: rest => pushL1n 0 rest
  | (.R01, d + 1) :: rest => (.R1, 0) :: (.R01, d) :: rest
  | (.RV, 0) :: rest => pushL_101111 rest
  | (.RV, d + 1) :: rest => pushL_101111 ((.RV, d) :: rest)
  | (.R1, d) :: rest => (.R1, d) :: rest

def pushRW (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.LW, d) :: rest => (.LW, d + k + 1) :: rest
  | R => (.LW, k) :: R

def pushR1n (k : ℕ) : List (TokL × ℕ) → List (TokL × ℕ)
  | (.L1, d) :: rest => (.L1, d + k + 1) :: rest
  | R => (.L1, k) :: R

def pushR0 : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (t, d) :: rest =>
      match t with
      | .L0 =>
          match d, rest with
          | 0, (.L1, m + 4) :: tail =>
              pushRW 0 (match m with | 0 => tail | m' + 1 => (.L1, m') :: tail)
          | _, _ => (.L0, d + 1) :: rest
      | .LW => (.L0, 0) :: (.LW, d) :: rest
      | .L1 => (.L0, 0) :: (.L1, d) :: rest

def pushR110 (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushR1n 1 (pushR0 R)

def pushR001 (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushR0 (pushR0 (pushR1n 0 R))

def pushR0001 (R : List (TokL × ℕ)) : List (TokL × ℕ) := pushR0 (pushR001 R)

def pushRFromLV (k : ℕ) (R : List (TokL × ℕ)) : List (TokL × ℕ) :=
  let r1 := pushR001 R
  let r2 := match k with | 0 => r1 | k' + 1 => pushRW k' r1
  pushR1n 3 r2

def decTok {Tok : Type} (t : Tok) : ℕ → List (Tok × ℕ) → List (Tok × ℕ)
  | 0, rest => rest
  | d + 1, rest => (t, d) :: rest

def stepMacro323 (s : GLCState ListCounterMode TokR TokL) :
    Option (GLCState ListCounterMode TokR TokL) :=
  match s.mode with
  | .mBL =>
      match s.R with
      | [] => some ⟨.mAR, pushL1n 1 s.L, [(.L1, 1)]⟩
      | (.LW, d) :: rest => some ⟨.mBL, pushLV d s.L, rest⟩
      | (.L1, 0) :: _ => none
      | (.L1, d + 1) :: rest =>
          let k := (d + 2) / 2
          let nR := if (d + 2) % 2 == 0 then rest else (.L1, 0) :: rest
          some ⟨.mBL, pushL01 (k - 1) s.L, nR⟩
      | (.L0, 0) :: (.L1, 0) :: tail =>
          some ⟨.mAR, pushL1n 0 s.L, pushR110 tail⟩
      | (.L0, 0) :: (.L1, d1 + 1) :: tail =>
          match s.L with
          | (.R1, _) :: _ =>
              some ⟨.mAR, pushL1n 0 s.L, pushR110 ((.L1, d1) :: tail)⟩
          | _ =>
              some ⟨.mBL, pushL0 (pushL1n d1 (popL0_tail s.L)), (.L0, 0) :: (.L1, 0) :: tail⟩
      | (.L0, 0) :: (.LW, dw) :: tail =>
          let r2 := decTok .LW dw tail
          some ⟨.mAR, pushL1n 1 s.L, pushR110 (pushR1n 4 r2)⟩
      | (.L0, 1) :: (.L1, d1) :: tail =>
          let r2 := decTok .L1 d1 tail
          some ⟨.mBL, pushL1n 2 s.L, r2⟩
      | (.L0, 1) :: (.LW, dw) :: tail =>
          some ⟨.mAR, pushL1n 1 s.L, (.L1, 1) :: (.LW, dw) :: tail⟩
      | (.L0, d + 2) :: rest =>
          let r2 := decTok .L0 d rest
          some ⟨.mAR, pushL1n 1 s.L, pushR110 r2⟩
      | (.L0, _) :: _ => some s
  | .mAR =>
      match s.L with
      | [] => some ⟨.mBL, [], pushR0 s.R⟩
      | (.RV, d) :: rest => some ⟨.mAR, rest, pushRFromLV d s.R⟩
      | (.R1, 0) :: [] => some ⟨.mBL, [], s.R⟩
      | (.R1, 0) :: (.R0, d0) :: tail =>
          some ⟨.mBL, decTok .R0 d0 tail, s.R⟩
      | (.R1, 0) :: (.R01, d01) :: tail =>
          some ⟨.mBL, pushL1n 0 (decTok .R01 d01 tail), s.R⟩
      | (.R1, 0) :: (.RV, dv) :: tail =>
          some ⟨.mBL, pushL_101111 (decTok .RV dv tail), s.R⟩
      | (.R1, 0) :: _ => some s
      | (.R1, d + 1) :: rest =>
          let k := (d + 2) / 2
          let nL := if (d + 2) % 2 == 0 then rest else (.R1, 0) :: rest
          some ⟨.mAR, nL, pushR1n (2 * k - 1) s.R⟩
      | (.R01, d + 2) :: rest =>
          let tl := decTok .R01 d rest
          some ⟨.mBL, pushL1n 3 tl, s.R⟩
      | (.R01, 1) :: rest => some ⟨.mAR, pushL1n 0 rest, pushR001 s.R⟩
      | (.R01, 0) :: [] => some ⟨.mAR, [], pushR001 s.R⟩
      | (.R01, 0) :: (.R1, d1) :: tail =>
          let l2 := decTok .R1 d1 tail
          some ⟨.mBL, pushL0 l2, s.R⟩
      | (.R01, 0) :: (.RV, dv) :: tail =>
          let tl := decTok .RV dv tail
          some ⟨.mBL, pushL1n 3 tl, pushR001 s.R⟩
      | (.R01, 0) :: (.R0, d0) :: tail =>
          match d0 with
          | 0 => some ⟨.mAR, tail, pushR001 s.R⟩
          | 1 => some ⟨.mAR, (.R0, 0) :: tail, pushR001 s.R⟩
          | 2 => some ⟨.mAR, (.R0, 1) :: tail, pushR001 s.R⟩
          | d0' + 3 =>
              let tl := decTok .R0 d0' tail
              some ⟨.mBL, tl, pushR0001 s.R⟩
      | (.R01, 0) :: _ => some s
      | (.R0, d + 2) :: rest =>
          let tl := decTok .R0 d rest
          some ⟨.mBL, tl, pushR0 s.R⟩
      | (.R0, 1) :: (.R01, d01) :: tail =>
          let tl := decTok .R01 d01 tail
          some ⟨.mBL, pushL1n 0 tl, pushR0 s.R⟩
      | (.R0, 1) :: (.RV, dv) :: tail =>
          let tl := decTok .RV dv tail
          some ⟨.mBL, pushL_101111 tl, pushR0 s.R⟩
      | (.R0, 0) :: (.RV, dv) :: tail =>
          let tl := decTok .RV dv tail
          some ⟨.mBL, pushL_011 tl, pushR110 s.R⟩
      | (.R0, 0) :: (.R01, d01) :: tail =>
          match d01 with
          | 0 => some ⟨.mAR, tail, pushR110 s.R⟩
          | 1 => some ⟨.mAR, (.R01, 0) :: tail, pushR110 s.R⟩
          | 2 => some ⟨.mAR, (.R01, 1) :: tail, pushR110 s.R⟩
          | d01' + 3 =>
              let tl := decTok .R01 d01' tail
              some ⟨.mBL, pushL1n 3 tl, pushR110 s.R⟩
      | (.R0, _) :: _ => some s

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validL s.R && validR s.L && dfaAcc (runRDFA (rootDFA s.mode s.R) s.L)

def stepMacro (s : GLCState ListCounterMode TokL TokR) :
    Option (GLCState ListCounterMode TokL TokR) :=
  (stepMacro323 ⟨s.mode, s.R, s.L⟩).map (fun s' => ⟨s'.mode, s'.R, s'.L⟩)

def startState : GLCState ListCounterMode TokL TokR :=
  ⟨.mBL, [(.L1, 1), (.L0, 0), (.L1, 1)], [(.R1, 0)]⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startState

def evalListCounterCfg : GLCState ListCounterMode TokL TokR → Cfg (Fin 2) (Fin 6)
  | ⟨.mBL, L, R⟩ => encCounterHalf specL L <{{1}} (([1, 1] : List (Fin 2)) +> encCounterHalf specR R)
  | ⟨.mAR, L, R⟩ => encCounterHalf specL L {{0}}> encCounterHalf specR R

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

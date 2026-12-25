/-
Runnable copy of DeepMind's macro steps for 1RB1LB_1LC0RE_0LE0LD_0LC---_1LA0RF_1RE1LC.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB1LB_1LC0RE_0LE0LD_0LCHHH_1LA0RF_1RE1LC/PriorGuarded.lean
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

inductive ListCounterMode
  | mBL
  | mCL
  | mER
  deriving DecidableEq, Repr

inductive TokL
  | L0001
  | L0
  | L1
  deriving DecidableEq, Repr

inductive TokR
  | R0111
  | R0
  | R1
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim _ := []
  body
    | .L0001 => [0, 0, 0, 1]
    | .L0    => [0]
    | .L1    => [1]
  sfx _ := []
  stride _ := 1
  offset _ := 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim _ := []
  body
    | .R0111 => [0, 1, 1, 1]
    | .R0    => [0]
    | .R1    => [1]
  sfx _ := []
  stride _ := 1
  offset _ := 1

def mkState (m : ListCounterMode) (a : List (TokR × ℕ)) (b : List (TokL × ℕ)) :
    GLCState ListCounterMode TokL TokR := ⟨m, b, a⟩

def pushA1 (n : ℕ) (A : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => A
  | n' + 1 =>
      match A with
      | (.R1, d) :: rest => (.R1, d + n' + 1) :: rest
      | _ => (.R1, n') :: A

def pushA0111 (n : ℕ) (A : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => A
  | n' + 1 =>
      match A with
      | (.R0111, d) :: rest => (.R0111, d + n' + 1) :: rest
      | _ => (.R0111, n') :: A

def pushA0 (n : ℕ) (A : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match n with
  | 0 => A
  | n' + 1 =>
      match A with
      | [] => []
      | (.R0, d) :: rest => (.R0, d + n' + 1) :: rest
      | (.R1, 2) :: rest =>
          let A2 := pushA0111 1 rest
          match n' with
          | 0 => A2
          | m + 1 => (.R0, m) :: A2
      | rest => (.R0, n') :: rest

def rep10A : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, A => A
  | m + 1, A => (.R1, 0) :: (.R0, 0) :: rep10A m A

def pushB1 (n : ℕ) (B : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => B
  | n' + 1 =>
      match B with
      | (.L1, d) :: rest => (.L1, d + n' + 1) :: rest
      | _ => (.L1, n') :: B

def pushB0001 (n : ℕ) (B : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => B
  | n' + 1 =>
      match B with
      | (.L0001, d) :: rest => (.L0001, d + n' + 1) :: rest
      | _ => (.L0001, n') :: B

def pushB0_raw (m : ℕ) (B : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match m with
  | 0 => B
  | m' + 1 =>
      match B with
      | [] => []
      | (.L0, d) :: rest => (.L0, d + m' + 1) :: rest
      | (.L0001, d) :: rest => (.L0, m') :: (.L0001, d) :: rest
      | (.L1, d) :: rest =>
          match m' with
          | 0 => (.L0, 0) :: (.L1, d) :: rest
          | 1 => (.L0, 1) :: (.L1, d) :: rest
          | 2 =>
              let after := match d with | 0 => rest | d' + 1 => (.L1, d') :: rest
              pushB0001 1 after
          | k + 3 =>
              let after := match d with | 0 => rest | d' + 1 => (.L1, d') :: rest
              (.L0, k) :: pushB0001 1 after

def pushB0 (n : ℕ) (B : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match n with
  | 0 => B
  | n' + 1 =>
      match B with
      | [] => []
      | (.L0, d) :: rest => pushB0_raw (n' + 1 + d + 1) rest
      | _ => pushB0_raw (n' + 1) B

def pushB_01 (B : List (TokL × ℕ)) : List (TokL × ℕ) :=
  (.L0, 0) :: pushB1 1 B

def pushB_0100 (k : ℕ) (B : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match k with
  | 0 => B
  | k' + 1 => pushB_01 (pushB0001 k' (pushB0 2 B))

def rep10B : ℕ → List (TokL × ℕ) → List (TokL × ℕ)
  | 0, B => B
  | m + 1, B => (.L1, 0) :: (.L0, 0) :: rep10B m B

def cSweepZeroB (m dL : ℕ) (B_tail : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match m with
  | 0 => (.L0, 0) :: (.L1, 0) :: (.L0001, dL) :: pushB1 1 B_tail
  | 1 => (.L0, 0) :: (.L1, 0) :: (.L0001, dL) :: pushB1 1 B_tail
  | m' + 2 =>
      (.L0, 0) :: (.L1, 0) :: (.L0001, dL - 1) :: (.L0, 1) ::
        rep10B m' ((.L1, 0) :: (.L0, 1) :: pushB1 2 B_tail)

def cSweepNil (A : List (TokR × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | (.R0111, 0) :: rest => some (mkState .mER ((.R1, 1) :: rest) [(.L0, 1), (.L1, 1)])
  | (.R0111, d + 1) :: rest =>
      some (mkState .mCL ((.R0, 0) :: rep10A 1 ((.R1, 1) :: (.R0111, d) :: rest)) [])
  | (.R0, d) :: (.R1, 0) :: rest2 =>
      some (mkState .mER rest2 [(.L0, 1), (.L1, d + 1)])
  | (.R0, d) :: (.R1, d2 + 1) :: rest2 =>
      some (mkState .mER ((.R1, d2) :: rest2) [(.L0, 1), (.L1, d + 1)])
  | (.R0, d) :: (.R0111, 0) :: rest2 =>
      some (mkState .mER ((.R1, 1) :: rest2) [(.L0, 1), (.L1, d + 2)])
  | (.R0, d) :: (.R0111, d2 + 1) :: rest2 =>
      some (mkState .mCL ((.R0, 0) :: rep10A ((d + 3) / 2) ((.R1, 1) :: (.R0111, d2) :: rest2)) [])
  | _ => none

def cSweepR01 (A : List (TokR × ℕ)) (B_tail : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | (.R0111, 0) :: rest =>
      some (mkState .mER ((.R1, 1) :: rest) ((.L0, 1) :: pushB1 2 B_tail))
  | (.R0111, d + 1) :: rest =>
      some (mkState .mCL ((.R0, 0) :: rep10A 1 ((.R1, 1) :: (.R0111, d) :: rest)) ((.L0, 0) :: B_tail))
  | (.R0, d) :: (.R1, 0) :: rest2 =>
      some (mkState .mER rest2 ((.L0, 1) :: pushB1 (d + 2) B_tail))
  | (.R0, d) :: (.R1, d2 + 1) :: rest2 =>
      some (mkState .mER ((.R1, d2) :: rest2) ((.L0, 1) :: pushB1 (d + 2) B_tail))
  | (.R0, d) :: (.R0111, 0) :: rest2 =>
      some (mkState .mER ((.R1, 1) :: rest2) ((.L0, 1) :: pushB1 (d + 3) B_tail))
  | (.R0, d) :: (.R0111, d2 + 1) :: rest2 =>
      some (mkState .mCL ((.R0, 0) :: rep10A ((d + 3) / 2) ((.R1, 1) :: (.R0111, d2) :: rest2)) ((.L0, 0) :: B_tail))
  | _ => none

def cSweepZero (A : List (TokR × ℕ)) (B_tail : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | (.R0111, 0) :: rest =>
      some (mkState .mER ((.R1, 1) :: rest) ((.L0, 1) :: (.L1, 1) :: pushB0 1 B_tail))
  | (.R0111, d + 1) :: rest =>
      some (mkState .mER rest (cSweepZeroB 1 (d + 1) B_tail))
  | (.R0, d) :: (.R1, 0) :: rest2 =>
      some (mkState .mER rest2 ((.L0, 1) :: (.L1, d + 1) :: pushB0 1 B_tail))
  | (.R0, d) :: (.R1, d2 + 1) :: rest2 =>
      some (mkState .mER ((.R1, d2) :: rest2) ((.L0, 1) :: (.L1, d + 1) :: pushB0 1 B_tail))
  | (.R0, d) :: (.R0111, 0) :: rest2 =>
      some (mkState .mER ((.R1, 1) :: rest2) ((.L0, 1) :: (.L1, d + 2) :: pushB0 1 B_tail))
  | (.R0, d) :: (.R0111, d2 + 1) :: rest2 =>
      some (mkState .mER rest2 (cSweepZeroB ((d + 3) / 2) (d2 + 1) B_tail))
  | _ => none

def stepB_B0001_aux (A1 : List (TokR × ℕ)) (d : ℕ) (Bs : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  let B_rem := match d with | 0 => Bs | d' + 1 => (.L0001, d') :: Bs
  match A1 with
  | (.R0111, 0) :: rest =>
      some (mkState .mER ((.R1, 1) :: rest) ((.L0, 1) :: pushB1 3 B_rem))
  | (.R0111, dA + 1) :: rest =>
      let A_mid := (.R0, 0) :: rep10A 1 ((.R1, 1) :: (.R0111, dA) :: rest)
      let A_out := match d with | 0 => A_mid | d' + 1 => (.R0111, d') :: A_mid
      some (mkState .mCL A_out (pushB_01 Bs))
  | (.R0, dA) :: (.R1, 0) :: rest2 =>
      some (mkState .mER rest2 ((.L0, 1) :: pushB1 (dA + 3) B_rem))
  | (.R0, dA) :: (.R1, d2 + 1) :: rest2 =>
      some (mkState .mER ((.R1, d2) :: rest2) ((.L0, 1) :: pushB1 (dA + 3) B_rem))
  | (.R0, dA) :: (.R0111, 0) :: rest2 =>
      some (mkState .mER ((.R1, 1) :: rest2) ((.L0, 1) :: pushB1 (dA + 4) B_rem))
  | (.R0, dA) :: (.R0111, d2 + 1) :: rest2 =>
      let A_mid := (.R0, 0) :: rep10A ((dA + 3) / 2) ((.R1, 1) :: (.R0111, d2) :: rest2)
      let A_out := match d with | 0 => A_mid | d' + 1 => (.R0111, d') :: A_mid
      some (mkState .mCL A_out (pushB_01 Bs))
  | _ => none

def stepB_B1_0 (A : List (TokR × ℕ)) (Bs : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match Bs with
  | [] => some (mkState .mBL (pushA0 2 A) [])
  | (.L0, 0) :: Bs2 => some (mkState .mBL (pushA0 2 A) Bs2)
  | (.L0, 1) :: Bs2 => some (mkState .mBL (pushA0 2 A) ((.L0, 0) :: Bs2))
  | (.L0, 2) :: Bs2 => some (mkState .mCL (pushA0 3 A) ((.L0, 0) :: Bs2))
  | (.L0, 3) :: Bs2 => cSweepR01 (pushA0 3 A) Bs2
  | (.L0, 4) :: Bs2 => cSweepZero (pushA0 3 A) Bs2
  | (.L0, d2' + 5) :: Bs2 => cSweepZero (pushA0 3 A) ((.L0, d2') :: Bs2)
  | (.L0001, 0) :: Bs2 => some (mkState .mBL (pushA0 2 A) ((.L0, 1) :: pushB1 1 Bs2))
  | (.L0001, d2' + 1) :: Bs2 =>
      some (mkState .mCL (pushA0111 (d2' + 1) (pushA0 3 A)) (pushB_01 Bs2))
  | (.L1, _) :: _ => none

def stepB (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match B with
  | [] => some (mkState .mCL (pushA0 1 A) [])
  | (.L0, 0) :: Bs => some (mkState .mCL (pushA0 1 A) Bs)
  | (.L0, 1) :: Bs => some (mkState .mCL (pushA0 1 A) ((.L0, 0) :: Bs))
  | (.L0, 2) :: Bs => cSweepR01 (pushA0 1 A) Bs
  | (.L0, 3) :: Bs => cSweepZero (pushA0 1 A) Bs
  | (.L0, d' + 4) :: Bs => cSweepZero (pushA0 1 A) ((.L0, d') :: Bs)
  | (.L0001, d) :: Bs => stepB_B0001_aux (pushA0 1 A) d Bs
  | (.L1, 0) :: Bs => stepB_B1_0 A Bs
  | (.L1, _ + 1) :: _ => none

def stepC_B0_0_B1_0 (A : List (TokR × ℕ)) (Bs2 : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match Bs2 with
  | [] => some (mkState .mCL (pushA0111 1 A) [])
  | (.L0001, d3) :: Bs3 => some (mkState .mCL (pushA0111 (d3 + 1) A) (pushB_01 Bs3))
  | (.L0, 0) :: Bs3 => some (mkState .mBL (pushA1 3 A) Bs3)
  | (.L0, 1) :: Bs3 => some (mkState .mCL (pushA0111 1 A) Bs3)
  | (.L0, 2) :: Bs3 => some (mkState .mCL (pushA0111 1 A) ((.L0, 0) :: Bs3))
  | (.L0, 3) :: Bs3 => cSweepR01 (pushA0111 1 A) Bs3
  | (.L0, 4) :: Bs3 => cSweepZero (pushA0111 1 A) Bs3
  | (.L0, d3' + 5) :: Bs3 => cSweepZero (pushA0111 1 A) ((.L0, d3') :: Bs3)
  | (.L1, _) :: _ => none

def stepC_B0_0 (A : List (TokR × ℕ)) (Bs : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match Bs with
  | (.L0001, 0) :: Bs2 => cSweepZero A (pushB_01 Bs2)
  | (.L0001, d2' + 1) :: Bs2 => cSweepZero A (pushB_01 ((.L0001, d2') :: Bs2))
  | (.L1, 0) :: Bs2 => stepC_B0_0_B1_0 A Bs2
  | (.L1, 1) :: Bs2 => some (mkState .mER (pushA1 1 A) (pushB0 2 Bs2))
  | (.L1, d2' + 2) :: Bs2 => some (mkState .mER (pushA1 1 A) (pushB0 2 ((.L1, d2') :: Bs2)))
  | _ => none

def stepC (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match B with
  | [] => cSweepNil A
  | (.L1, 0) :: Bs => some (mkState .mER A (pushB0 1 Bs))
  | (.L1, d' + 1) :: Bs => some (mkState .mER A (pushB0 1 ((.L1, d') :: Bs)))
  | (.L0001, 0) :: Bs => cSweepZero A (pushB1 1 Bs)
  | (.L0001, d' + 1) :: Bs => cSweepZero A (pushB1 1 ((.L0001, d') :: Bs))
  | (.L0, 0) :: Bs => stepC_B0_0 A Bs
  | (.L0, 1) :: Bs => cSweepR01 A Bs
  | (.L0, 2) :: Bs => cSweepZero A Bs
  | (.L0, d' + 3) :: Bs => cSweepZero A ((.L0, d') :: Bs)

def el00_B0 (A_rem : List (TokR × ℕ)) (d : ℕ) (Bs : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match d with
  | 0 => some (mkState .mBL (pushA1 3 A_rem) Bs)
  | 1 => some (mkState .mBL (pushA1 3 A_rem) ((.L0, 0) :: Bs))
  | 2 =>
      match Bs with
      | (.L0001, 0) :: Bs2 =>
          some (mkState .mBL (pushA1 1 A_rem)
            ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: (.L1, 1) :: (.L0, 0) :: pushB1 1 Bs2))
      | (.L0001, d2' + 1) :: Bs2 =>
          some (mkState .mBL (pushA1 1 A_rem)
            ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: (.L1, 1) :: (.L0, 0) :: pushB1 1 ((.L0001, d2') :: Bs2)))
      | _ => none
  | 3 =>
      match Bs with
      | (.L0001, 0) :: Bs2 =>
          some (mkState .mBL (pushA1 1 A_rem)
            ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: (.L1, 1) :: (.L0, 1) :: pushB1 1 Bs2))
      | (.L0001, d2' + 1) :: Bs2 =>
          some (mkState .mBL (pushA1 1 A_rem)
            ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: (.L1, 1) :: (.L0, 1) :: pushB1 1 ((.L0001, d2') :: Bs2)))
      | _ => none
  | 4 => some (mkState .mBL (pushA1 1 A_rem) ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushB1 2 Bs))
  | d' + 5 =>
      some (mkState .mBL (pushA1 1 A_rem)
        ((.L0, 0) :: (.L1, 0) :: (.L0, 1) :: pushB1 2 ((.L0, d') :: Bs)))

def el00 (A_rem : List (TokR × ℕ)) (B : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match B with
  | [] => some (mkState .mBL (pushA1 3 A_rem) [])
  | (.L0, d) :: Bs => el00_B0 A_rem d Bs
  | (.L0001, d) :: Bs => some (mkState .mCL (pushA0111 (d + 1) A_rem) (pushB_01 Bs))
  | (.L1, 0) :: [] => none
  | (.L1, 0) :: b2 :: Bs => some (mkState .mBL (pushA1 1 A_rem) (pushB0 2 (b2 :: Bs)))
  | (.L1, d' + 1) :: Bs => some (mkState .mBL (pushA1 1 A_rem) (pushB0 2 ((.L1, d') :: Bs)))

def stepE (A : List (TokR × ℕ)) (B : List (TokL × ℕ)) : Option (GLCState ListCounterMode TokL TokR) :=
  match A with
  | [] =>
      match B with
      | [(.L1, 0)] => some (mkState .mBL [(.R1, 0)] [])
      | _ => el00 [] B
  | (.R1, d) :: As => some (mkState .mBL ((.R1, d) :: As) B)
  | (.R0111, d) :: As => some (mkState .mER As (pushB_0100 (d + 1) B))
  | (.R0, 0) :: As =>
      match As with
      | (.R1, 0) :: As2 => some (mkState .mER As2 (pushB_01 B))
      | (.R1, d2' + 1) :: As2 => some (mkState .mER ((.R1, d2') :: As2) (pushB_01 B))
      | _ => none
  | (.R0, 1) :: As =>
      match B with
      | [(.L1, 0)] => some (mkState .mBL (pushA1 1 As) [])
      | _ => el00 As B
  | (.R0, 2) :: As =>
      match B with
      | [(.L1, 0)] => some (mkState .mBL (pushA1 1 ((.R0, 0) :: As)) [])
      | _ => el00 ((.R0, 0) :: As) B
  | (.R0, 3) :: As =>
      match B with
      | [(.L1, 0)] => some (mkState .mBL (pushA1 1 ((.R0, 1) :: As)) [])
      | _ => el00 ((.R0, 1) :: As) B
  | (.R0, d' + 4) :: As =>
      match B with
      | [(.L1, 0)] => some (mkState .mBL (pushA1 3 ((.R0, d') :: As)) [(.L0, 0), (.L1, 1)])
      | _ => el00 ((.R0, d' + 2) :: As) B

def stepMacro (s : GLCState ListCounterMode TokL TokR) : Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mBL => stepB s.R s.L
  | .mCL => stepC s.R s.L
  | .mER => stepE s.R s.L

def startState : GLCState ListCounterMode TokL TokR :=
  mkState .mBL [(.R1, 0)] [(.L1, 0)]

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  match s.mode with
  | .mBL => encCounterHalf specL s.L <{{2}} encCounterHalf specR s.R
  | .mCL => encCounterHalf specL s.L <{{4}} encCounterHalf specR s.R
  | .mER => encCounterHalf specL s.L {{5}}> encCounterHalf specR s.R

def dmStart := startState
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

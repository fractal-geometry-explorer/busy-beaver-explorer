/-
Runnable copy of DeepMind's macro steps for 1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_---1LA.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/OneSidedWordStackReduction/M_1RB0LF_1LC0RC_1RA1LD_0RB0LE_1LC0LB_HHH1LA/PriorGuarded.lean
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
  | mBR
  | mCL
  | mEL
  | mFL
  deriving DecidableEq, Repr

inductive TokL
  | Z
  | O
  | W
  deriving DecidableEq, Repr

inductive TokR
  | Z
  | O
  | W
  deriving DecidableEq, Repr

def specL : CounterRecordSpec (Fin 2) TokL where
  delim  | _ => []
  body   | .Z => [0] | .O => [1] | .W => [0, 1, 1]
  sfx    | _ => []
  stride | _ => 1
  offset | _ => 1

def specR : CounterRecordSpec (Fin 2) TokR where
  delim  | _ => []
  body   | .Z => [0] | .O => [1] | .W => [0, 1, 1]
  sfx    | _ => []
  stride | _ => 1
  offset | _ => 1

def rPush (r : Fin 8) (b : Fin 2) : Fin 8 :=
  cond (Nat.beq b.val 0)
    (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (5 : Fin 8) (4 : Fin 8)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (4 : Fin 8) (5 : Fin 8)) (cond (Nat.beq r.val 0) (0 : Fin 8) (2 : Fin 8))))
    (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (7 : Fin 8) (6 : Fin 8)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (6 : Fin 8) (7 : Fin 8)) (cond (Nat.beq r.val 0) (1 : Fin 8) (3 : Fin 8))))

def dfaStep (c : Fin 22) (b : Fin 2) : Fin 22 :=
  cond (Nat.beq b.val 0)
    (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) (2 : Fin 22) (cond (Nat.beq c.val 20) (4 : Fin 22) (17 : Fin 22))) (cond (Nat.beq c.val 16) (17 : Fin 22) (cond (Nat.beq c.val 17) (15 : Fin 22) (11 : Fin 22)))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) (6 : Fin 22) (cond (Nat.beq c.val 14) (18 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 11) (15 : Fin 22) (17 : Fin 22)))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) (11 : Fin 22) (cond (Nat.beq c.val 9) (2 : Fin 22) (14 : Fin 22))) (cond (Nat.beq c.val 5) (4 : Fin 22) (cond (Nat.beq c.val 6) (8 : Fin 22) (2 : Fin 22)))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) (4 : Fin 22) (cond (Nat.beq c.val 3) (6 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 0) (0 : Fin 22) (2 : Fin 22)))))
    (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) (13 : Fin 22) (cond (Nat.beq c.val 20) (4 : Fin 22) (13 : Fin 22))) (cond (Nat.beq c.val 16) (4 : Fin 22) (cond (Nat.beq c.val 17) (16 : Fin 22) (21 : Fin 22)))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) (7 : Fin 22) (cond (Nat.beq c.val 14) (19 : Fin 22) (20 : Fin 22))) (cond (Nat.beq c.val 11) (16 : Fin 22) (13 : Fin 22)))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) (12 : Fin 22) (cond (Nat.beq c.val 9) (13 : Fin 22) (7 : Fin 22))) (cond (Nat.beq c.val 5) (4 : Fin 22) (cond (Nat.beq c.val 6) (9 : Fin 22) (10 : Fin 22)))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) (5 : Fin 22) (cond (Nat.beq c.val 3) (7 : Fin 22) (4 : Fin 22))) (cond (Nat.beq c.val 0) (1 : Fin 22) (3 : Fin 22)))))

def accMode (m : ListCounterMode) (r : Fin 8) (c : Fin 22) : Bool :=
  match m with
  | .mAR => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) true) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) true)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) false true)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) false) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.beq r.val 0) false (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) true false)))))))
  | .mBR => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true (cond (Nat.beq c.val 17) false true))) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true (cond (Nat.beq c.val 14) true false)) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) true (cond (Nat.beq c.val 5) true (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 4) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) false)) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) true (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false true) (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) true)))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) true false) (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) false (cond (Nat.beq c.val 3) true false)) (cond (Nat.beq c.val 0) false true)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) true false)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) true false)) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) true false)))))))
  | .mCL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) false true))) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false))) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true))))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) false (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) (cond (Nat.beq c.val 19) true (cond (Nat.beq c.val 20) false true)) false) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) false true))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) false (cond (Nat.beq c.val 9) true false)) false) (cond (Nat.ble 2 c.val) false (cond (Nat.beq c.val 0) false true)))))))
  | .mEL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 2 r.val) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) false (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) false (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false (cond (Nat.beq c.val 14) true false)) false)) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) false (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) false)))))
  | .mFL => (cond (Nat.ble 4 r.val) (cond (Nat.ble 6 r.val) (cond (Nat.beq r.val 6) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) (cond (Nat.beq c.val 13) false true) (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) (cond (Nat.beq c.val 5) false (cond (Nat.beq c.val 6) true false))) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) (cond (Nat.beq c.val 0) true false)))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false)) (cond (Nat.ble 2 r.val) (cond (Nat.beq r.val 2) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false true)) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) false))) (cond (Nat.beq r.val 0) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) false) false) (cond (Nat.ble 11 c.val) (cond (Nat.ble 16 c.val) (cond (Nat.ble 19 c.val) false (cond (Nat.beq c.val 16) false (cond (Nat.beq c.val 17) true false))) (cond (Nat.ble 13 c.val) false (cond (Nat.beq c.val 11) true false))) (cond (Nat.ble 5 c.val) (cond (Nat.ble 8 c.val) (cond (Nat.beq c.val 8) true false) false) (cond (Nat.ble 2 c.val) (cond (Nat.beq c.val 2) true false) false))))))

def rStepW (r : Fin 8) : Fin 8 :=
  rPush (rPush (rPush r 1) 1) 0

def rStepRec (r : Fin 8) (t : TokL) (d : ℕ) : Fin 8 :=
  match t with
  | .Z => match d with
          | 0 => rPush r 0
          | _ => rPush (rPush r 0) 0
  | .O => match d with
          | 0 => rPush r 1
          | 1 => rPush (rPush r 1) 1
          | _ => rPush (rPush (rPush r 1) 1) 1
  | .W => rStepW r

def dfaL : List (TokL × ℕ) → Fin 8
  | [] => 0
  | (t, d) :: rest => rStepRec (dfaL rest) t d

def dfaStepW (c : Fin 22) : Fin 22 :=
  dfaStep (dfaStep (dfaStep c 1) 1) 0

def dfaStepRec (c : Fin 22) (t : TokR) (d : ℕ) : Fin 22 :=
  match t with
  | .Z => match d with
          | 0 => dfaStep c 0
          | 1 => dfaStep (dfaStep c 0) 0
          | 2 => dfaStep (dfaStep (dfaStep c 0) 0) 0
          | 3 => dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0
          | _ => dfaStep (dfaStep (dfaStep (dfaStep (dfaStep c 0) 0) 0) 0) 0
  | .O => match d with
          | 0 => dfaStep c 1
          | 1 => dfaStep (dfaStep c 1) 1
          | d' + 2 =>
            let c3 := dfaStep (dfaStep (dfaStep c 1) 1) 1
            if d' % 2 == 0 then c3 else dfaStep c3 1
  | .W => match d with
          | 0 => dfaStepW c
          | _ => dfaStepW (dfaStepW c)

def dfaR : List (TokR × ℕ) → Fin 22
  | [] => 0
  | (t, d) :: rest => dfaStepRec (dfaR rest) t d

def validSideL : List (TokL × ℕ) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [_] => true
  | (.Z, _) :: (.O, _ + 1) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => if t₁ == t₂ then false else validSideL ((t₂, d₂) :: rest)

def validSideR : List (TokR × ℕ) → Bool
  | [] => true
  | [(.Z, _)] => false
  | [_] => true
  | (.Z, _) :: (.O, _ + 1) :: _ => false
  | (t₁, _) :: (t₂, d₂) :: rest => if t₁ == t₂ then false else validSideR ((t₂, d₂) :: rest)

def validState (s : GLCState ListCounterMode TokL TokR) : Bool :=
  validSideL s.L && validSideR s.R && accMode s.mode (dfaL s.L) (dfaR s.R)

def pushOL (cnt : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.O, d) :: rest => (.O, d + k + 1) :: rest
    | _ => (.O, k) :: xs

def pushWL (cnt : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.W, d) :: rest => (.W, d + k + 1) :: rest
    | _ => (.W, k) :: xs

def pushZ1L : List (TokL × ℕ) → List (TokL × ℕ)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + 1) :: rest
  | (.W, d) :: rest => (.Z, 0) :: (.W, d) :: rest
  | (.O, 0) :: rest => (.Z, 0) :: (.O, 0) :: rest
  | (.O, 1) :: rest => pushWL 1 rest
  | (.O, d + 2) :: rest => (.W, 0) :: (.O, d) :: rest

def pushZL (cnt : ℕ) (xs : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match cnt with
  | 0 => xs
  | 1 => pushZ1L xs
  | k + 2 =>
    match pushZ1L xs with
    | [] => []
    | (.Z, d) :: rest => (.Z, d + k + 1) :: rest
    | ys => (.Z, k) :: ys

def pushOR (cnt : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.O, d) :: rest => (.O, d + k + 1) :: rest
    | _ => (.O, k) :: xs

def pushWR (cnt : ℕ) (xs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match cnt with
  | 0 => xs
  | k + 1 =>
    match xs with
    | (.W, d) :: rest => (.W, d + k + 1) :: rest
    | _ => (.W, k) :: xs

def pushZ1R : List (TokR × ℕ) → List (TokR × ℕ)
  | [] => []
  | (.Z, d) :: rest => (.Z, d + 1) :: rest
  | (.W, d) :: rest => (.Z, 0) :: (.W, d) :: rest
  | (.O, 0) :: rest => (.Z, 0) :: (.O, 0) :: rest
  | (.O, 1) :: rest => pushWR 1 rest
  | (.O, d + 2) :: rest => (.W, 0) :: (.O, d) :: rest

def repZOR : ℕ → List (TokR × ℕ)
  | 0 => []
  | k + 1 => (.Z, 0) :: (.O, 0) :: repZOR k

def push01PairsR : ℕ → List (TokR × ℕ) → List (TokR × ℕ)
  | 0, xs => xs
  | q + 1, xs => repZOR q ++ pushZ1R (pushOR 1 xs)

def tailZL (a : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with | 0 => Ls | a' + 1 => (.Z, a') :: Ls

def tailWL (a : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with | 0 => Ls | a' + 1 => (.W, a') :: Ls

def tailOL (a : ℕ) (Ls : List (TokL × ℕ)) : List (TokL × ℕ) :=
  match a with | 0 => Ls | a' + 1 => (.O, a') :: Ls

def tailZR (a : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match a with | 0 => Rs | a' + 1 => (.Z, a') :: Rs

def tailWR (a : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match a with | 0 => Rs | a' + 1 => (.W, a') :: Rs

def tailOR (a : ℕ) (Rs : List (TokR × ℕ)) : List (TokR × ℕ) :=
  match a with | 0 => Rs | a' + 1 => (.O, a') :: Rs

def stepMacro (s : GLCState ListCounterMode TokL TokR) : Option (GLCState ListCounterMode TokL TokR) :=
  match s.mode with
  | .mAR =>
    match s.R with
    | [] => some ⟨.mBR, pushOL 1 s.L, []⟩
    | (.Z, 0) :: Rt => some ⟨.mBR, pushOL 1 s.L, Rt⟩
    | (.Z, d + 1) :: Rt => some ⟨.mCL, pushOL 1 s.L, pushOR 1 (tailZR d Rt)⟩
    | (.O, d) :: Rt => some ⟨.mFL, s.L, pushZ1R (tailOR d Rt)⟩
    | (.W, d) :: Rt =>
      let mm := d / 2
      if d % 2 == 0 then
        some ⟨.mBR, pushWL (2 * mm) (pushZ1L (pushOL 1 s.L)), pushOR 1 Rt⟩
      else
        some ⟨.mAR, pushOL 1 (pushWL (2 * mm + 1) (pushZ1L (pushOL 1 s.L))), Rt⟩
  | .mBR =>
    match s.R with
    | [] => some ⟨.mCL, s.L, [(.O, 0)]⟩
    | (.Z, d) :: Rt => some ⟨.mCL, s.L, pushOR 1 (tailZR d Rt)⟩
    | (.W, d) :: Rt => some ⟨.mCL, s.L, pushOR 3 (tailWR d Rt)⟩
    | (.O, d) :: Rt =>
      let L1 := pushZL (d + 1) s.L
      match Rt with
      | [] => some ⟨.mAR, pushOL 1 L1, []⟩
      | (.Z, 0) :: Rt2 => some ⟨.mAR, pushOL 1 L1, Rt2⟩
      | (.Z, 1) :: Rt2 => some ⟨.mBR, pushOL 2 L1, Rt2⟩
      | (.Z, e + 2) :: Rt2 => some ⟨.mCL, pushOL 2 L1, pushOR 1 (tailZR e Rt2)⟩
      | (.W, e) :: Rt2 =>
        match s.L with
        | [] =>
          if e % 2 == 0 then
            some ⟨.mAR, [(.O, 0), (.W, e)], Rt2⟩
          else
            some ⟨.mBR, [(.W, e)], pushOR 1 Rt2⟩
        | _ :: _ =>
          some ⟨.mFL, pushOL 1 L1, pushZ1R (pushOR 1 (tailWR e Rt2))⟩
      | (.O, _) :: _ => none
  | .mCL =>
    match s.L with
    | [] => some ⟨.mAR, [(.O, 0)], s.R⟩
    | (.Z, d) :: Lt => some ⟨.mAR, pushOL 1 (tailZL d Lt), s.R⟩
    | (.W, d) :: Lt => some ⟨.mAR, pushOL 3 (tailWL d Lt), s.R⟩
    | (.O, 0) :: Lt => some ⟨.mBR, Lt, pushOR 1 s.R⟩
    | (.O, 1) :: Lt => some ⟨.mEL, Lt, pushZ1R (pushOR 1 s.R)⟩
    | (.O, 2) :: Lt =>
      let R1 := pushZ1R (pushZ1R (pushOR 1 s.R))
      match Lt with
      | [] => some ⟨.mCL, [], pushOR 1 R1⟩
      | (.Z, 0) :: Lt2 => some ⟨.mCL, Lt2, pushOR 1 R1⟩
      | (.Z, e + 1) :: Lt2 => some ⟨.mAR, pushOL 1 (tailZL e Lt2), pushOR 1 R1⟩
      | (.W, e) :: Lt2 => some ⟨.mEL, Lt2, pushWR (e + 1) R1⟩
      | (.O, _) :: _ => none
    | (.O, d + 3) :: Lt =>
      some ⟨.mAR, pushOL 1 (pushZ1L (tailOL d Lt)), pushZ1R (pushOR 1 s.R)⟩
  | .mEL =>
    match s.L with
    | [] => some ⟨.mCL, [], pushOR 1 s.R⟩
    | (.Z, 0) :: Lt => some ⟨.mCL, Lt, pushOR 1 s.R⟩
    | (.Z, d + 1) :: Lt => some ⟨.mAR, pushOL 1 (tailZL d Lt), pushOR 1 s.R⟩
    | (.W, d) :: Lt => some ⟨.mEL, Lt, pushWR (d + 1) s.R⟩
    | (.O, 0) :: Lt =>
      let R1 := pushZ1R s.R
      match Lt with
      | [] => some ⟨.mCL, [], pushOR 1 R1⟩
      | (.Z, 0) :: Lt2 => some ⟨.mCL, Lt2, pushOR 1 R1⟩
      | (.Z, e + 1) :: Lt2 => some ⟨.mAR, pushOL 1 (tailZL e Lt2), pushOR 1 R1⟩
      | (.W, e) :: Lt2 => some ⟨.mEL, Lt2, pushWR (e + 1) R1⟩
      | (.O, _) :: _ => none
    | (.O, d + 1) :: Lt =>
      some ⟨.mAR, pushOL 1 (pushZ1L (tailOL d Lt)), s.R⟩
  | .mFL =>
    match s.L with
    | [] => none
    | (.Z, _) :: _ => none
    | (.W, _) :: _ => none
    | (.O, d) :: Lt =>
      let q := d / 2
      if d % 2 == 1 then
        some ⟨.mFL, Lt, push01PairsR (q + 1) s.R⟩
      else
        let R1 := pushOR 1 (push01PairsR q s.R)
        match Lt with
        | [] => some ⟨.mBR, [(.O, 0)], R1⟩
        | (.Z, e) :: Lt2 => some ⟨.mBR, pushOL 1 (tailZL e Lt2), R1⟩
        | (.W, e) :: Lt2 => some ⟨.mBR, pushOL 3 (tailWL e Lt2), R1⟩
        | (.O, _) :: _ => none

def startCfg : GLCState ListCounterMode TokL TokR :=
  ⟨.mBR, [(.O, 0)], []⟩

def sys : GuardedListCounterSys (Fin 2) ListCounterMode TokL TokR where
  specL := specL
  specR := specR
  validState := validState
  stepMacro := stepMacro
  start := startCfg

def evalListCounterCfg (s : GLCState ListCounterMode TokL TokR) : Cfg (Fin 2) (Fin 6) :=
  let l := encCounterHalf specL s.L
  let r := encCounterHalf specR s.R
  match s.mode with
  | .mAR => l {{(0 : Fin 6)}}> r
  | .mBR => l {{(1 : Fin 6)}}> r
  | .mCL => l <{{(2 : Fin 6)}} r
  | .mEL => l <{{(4 : Fin 6)}} r
  | .mFL => l <{{(5 : Fin 6)}} r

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

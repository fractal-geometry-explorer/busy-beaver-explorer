/-
Runnable copy of DeepMind's macro steps for 1RB0RD_0LC1LD_1RA1LA_1RE1LB_---0RF_1RA1RF.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/StackReduction/M_1RB0RD_0LC1LD_1RA1LA_1RE1LB_HHH0RF_1RA1RF.lean
    (main, commit b4d84c3)
Copyright 2026 Google LLC, Apache License 2.0 (tools/outside/LICENSE-APACHE). Changed: definitions extracted by
tools/outside/dm_extract.py into plain Lean 4.34 without Mathlib; the proofs are left out.

DeepMind's file proves its rules one theorem at a time and has no step function. Each `dmR` below is one of those
theorems read as a rewriting rule; the first that applies is used. Rules that could not be turned into code are left out.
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

namespace SixState
abbrev A : Fin 6 := 0
abbrev B : Fin 6 := 1
abbrev C : Fin 6 := 2
abbrev D : Fin 6 := 3
abbrev E : Fin 6 := 4
abbrev F : Fin 6 := 5
end SixState

def A : Fin 6 := 0

def B : Fin 6 := 1

def F : Fin 6 := 5

def encLeft1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | a :: L => ((encLeft1 L).cons 0) <+ (([1] : List (Fin 2)) ^ (a + 1))

def encRight1 : List ℕ → ListBlank (Fin 2)
  | [] => default
  | d :: R => (([1] : List (Fin 2)) ^ (d + 1)) +> ((encRight1 R).cons 0)

def bumpHead : List ℕ → List ℕ
  | [] => [0]
  | b :: L => (b + 1) :: L

def cfg_BR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{B}}> (encRight1 R)

def cfg_FL (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) <{{F}} (encRight1 R)

def cfg_AR (L R : List ℕ) : Cfg (Fin 2) (Fin 6) :=
  (encLeft1 L) {{A}}> (encRight1 R)

inductive StackMode
  | BR
  | FL
  | AR
  | FL_0
  deriving DecidableEq, Repr

def evalStackCfg1 : StackMode → List ℕ → List ℕ → Cfg (Fin 2) (Fin 6)
  | .BR, L, R => cfg_BR L R
  | .FL, L, R => cfg_FL L R
  | .AR, L, R => cfg_AR L R
  | .FL_0, L, R => cfg_FL (0 :: L) R

inductive DMSt where
  | cfg_AR (a0 : List ℕ) (a1 : List ℕ)
  | cfg_BR (a0 : List ℕ) (a1 : List ℕ)
  | cfg_FL (a0 : List ℕ) (a1 : List ℕ)
  | evalStackCfg1 (a0 : StackMode) (a1 : List ℕ) (a2 : List ℕ)
deriving Repr

-- R:rule_FL_drain_cons
def dmR0 : DMSt → Option (Option DMSt)
  | .cfg_FL (a :: L) (d :: R) => some (some (.cfg_AR ((a + d + 2) :: L) R))
  | _ => none

-- R:sweep_AR_one_even
def dmR1 : DMSt → Option (Option DMSt)
  | .cfg_AR ((dmv1) :: L) (1 :: R) => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 2 = 0 then (let k := (dmv1 - 0) / 2; some (some (.cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ R)))) else none
  | _ => none

-- R:sweep_AR_one_odd
def dmR2 : DMSt → Option (Option DMSt)
  | .cfg_AR ((dmv1) :: L) (1 :: R) => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 2 = 0 then (let k := (dmv1 - 1) / 2; some (some (.cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ R)))) else none
  | _ => none

-- R:sweep_AR_one_three_even
def dmR3 : DMSt → Option (Option DMSt)
  | .cfg_AR ((dmv1) :: L) [1, 3] => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 2 = 0 then (let k := (dmv1 - 0) / 2; some (some (.cfg_BR (bumpHead L) (List.replicate (k + 2) 0 ++ [3])))) else none
  | _ => none

-- R:sweep_AR_one_three_odd
def dmR4 : DMSt → Option (Option DMSt)
  | .cfg_AR ((dmv1) :: L) [1, 3] => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 2 = 0 then (let k := (dmv1 - 1) / 2; some (some (.cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 2) 0 ++ [3])))) else none
  | _ => none

-- R:sweep_BR_odd_to_AR
def dmR5 : DMSt → Option (Option DMSt)
  | .cfg_BR ((dmv1) :: L') (d :: R') => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 2 = 0 then (let k := (dmv1 - 1) / 2; some (some (.cfg_AR ((d + 2 * k + 2) :: bumpHead L') R'))) else none
  | _ => none

-- R:sweep_AR_succ_even
def dmR6 : DMSt → Option (Option DMSt)
  | .cfg_AR ((dmv1) :: L) ((d + 1) :: R') => if dmv1 ≥ 0 ∧ (dmv1 - 0) % 2 = 0 then (let k := (dmv1 - 0) / 2; some (some (.cfg_BR (bumpHead L) (List.replicate (k + 1) 0 ++ (d :: R'))))) else none
  | _ => none

-- R:sweep_AR_succ_odd
def dmR7 : DMSt → Option (Option DMSt)
  | .cfg_AR ((dmv1) :: L) ((d + 1) :: R') => if dmv1 ≥ 1 ∧ (dmv1 - 1) % 2 = 0 then (let k := (dmv1 - 1) / 2; some (some (.cfg_BR (bumpHead (bumpHead L)) (List.replicate (k + 1) 0 ++ (d :: R'))))) else none
  | _ => none

-- R:sweep_AR_zero_add_two_cons_to_AR
def dmR8 : DMSt → Option (Option DMSt)
  | .cfg_AR L (0 :: (d1 + 2) :: d2 :: R') => some (some (.cfg_AR ((d1 + 2) :: 0 :: L) (d2 :: R')))
  | _ => none

-- R:rule_BR_nil_nil
def dmR9 : DMSt → Option (Option DMSt)
  | .cfg_BR [] [] => some (some (.cfg_AR [0] []))
  | _ => none

-- R:rule_BR_zero_nil
def dmR10 : DMSt → Option (Option DMSt)
  | .cfg_BR (0 :: L) [] => some (some (.cfg_BR (bumpHead L) [0]))
  | _ => none

-- R:rule_BR_one_nil
def dmR11 : DMSt → Option (Option DMSt)
  | .cfg_BR (1 :: L) [] => some (some (.cfg_BR (bumpHead (bumpHead L)) [0]))
  | _ => none

-- R:rule_BR_add_two_nil
def dmR12 : DMSt → Option (Option DMSt)
  | .cfg_BR ((a + 2) :: L) [] => some (some (.cfg_AR (a :: L) [1]))
  | _ => none

-- R:rule_BR_nil_zero
def dmR13 : DMSt → Option (Option DMSt)
  | .cfg_BR [] (0 :: R) => some (some (.cfg_AR [0, 0] R))
  | _ => none

-- R:rule_BR_nil_one
def dmR14 : DMSt → Option (Option DMSt)
  | .cfg_BR [] (1 :: R) => some (some (.cfg_AR [1, 0] R))
  | _ => none

-- R:rule_BR_nil_add_two
def dmR15 : DMSt → Option (Option DMSt)
  | .cfg_BR [] ((d + 2) :: R) => some (some (.cfg_FL [0, 0] (d :: R)))
  | _ => none

-- R:rule_BR_zero_only_cons
def dmR16 : DMSt → Option (Option DMSt)
  | .cfg_BR [0] (d :: R) => some (some (.cfg_BR [1] ((d + 1) :: R)))
  | _ => none

-- R:rule_BR_zero_zero_cons
def dmR17 : DMSt → Option (Option DMSt)
  | .cfg_BR (0 :: 0 :: L) (d :: R) => some (some (.cfg_BR (bumpHead L) (0 :: (d + 1) :: R)))
  | _ => none

-- R:rule_BR_zero_one_cons
def dmR18 : DMSt → Option (Option DMSt)
  | .cfg_BR (0 :: 1 :: L) (d :: R) => some (some (.cfg_BR (bumpHead (bumpHead L)) (0 :: (d + 1) ::
      R)))
  | _ => none

-- R:rule_BR_zero_add_two_cons
def dmR19 : DMSt → Option (Option DMSt)
  | .cfg_BR (0 :: (a + 2) :: L) (d :: R) => some (some (.cfg_AR (a :: L) (1 :: (d + 1) :: R)))
  | _ => none

-- R:rule_BR_one_cons
def dmR20 : DMSt → Option (Option DMSt)
  | .cfg_BR (1 :: L) (d :: R) => some (some (.cfg_FL (0 :: bumpHead L) (d :: R)))
  | _ => none

-- R:rule_BR_add_two_cons
def dmR21 : DMSt → Option (Option DMSt)
  | .cfg_BR ((a + 2) :: L) (d :: R) => some (some (.cfg_BR (a :: L) ((d + 2) :: R)))
  | _ => none

-- R:rule_FL_nil
def dmR22 : DMSt → Option (Option DMSt)
  | .cfg_FL [] R => some (some (.cfg_AR [0] R))
  | _ => none

-- R:rule_FL_cons_nil
def dmR23 : DMSt → Option (Option DMSt)
  | .cfg_FL (a :: L) [] => some (some (.cfg_AR ((a + 1) :: L) []))
  | _ => none

-- R:rule_FL_cons_zero
def dmR24 : DMSt → Option (Option DMSt)
  | .cfg_FL (a :: L) (0 :: R) => some (some (.cfg_AR ((a + 2) :: L) R))
  | _ => none

-- R:rule_FL_cons_succ
def dmR25 : DMSt → Option (Option DMSt)
  | .cfg_FL (a :: L) ((d + 1) :: R) => some (some (.cfg_FL ((a + 1) :: L) (d :: R)))
  | _ => none

-- R:rule_AR_nil
def dmR26 : DMSt → Option (Option DMSt)
  | .cfg_AR L [] => some (some (.cfg_BR (bumpHead L) []))
  | _ => none

-- R:rule_AR_zero_nil
def dmR27 : DMSt → Option (Option DMSt)
  | .cfg_AR L [0] => some none
  | _ => none

-- R:rule_AR_zero_zero
def dmR28 : DMSt → Option (Option DMSt)
  | .cfg_AR L (0 :: 0 :: R) => some (some (.cfg_AR (0 :: 0 :: L) R))
  | _ => none

-- R:rule_AR_zero_one
def dmR29 : DMSt → Option (Option DMSt)
  | .cfg_AR L (0 :: 1 :: R) => some (some (.cfg_AR (1 :: 0 :: L) R))
  | _ => none

-- R:rule_AR_zero_add_two
def dmR30 : DMSt → Option (Option DMSt)
  | .cfg_AR L (0 :: (d + 2) :: R) => some (some (.cfg_FL (0 :: 0 :: L) (d :: R)))
  | _ => none

-- R:rule_AR_nil_succ
def dmR31 : DMSt → Option (Option DMSt)
  | .cfg_AR [] ((d + 1) :: R) => some (some (.cfg_BR [1] (d :: R)))
  | _ => none

-- R:rule_AR_zero_succ
def dmR32 : DMSt → Option (Option DMSt)
  | .cfg_AR (0 :: L) ((d + 1) :: R) => some (some (.cfg_BR (bumpHead L) (0 :: d :: R)))
  | _ => none

-- R:rule_AR_one_succ
def dmR33 : DMSt → Option (Option DMSt)
  | .cfg_AR (1 :: L) ((d + 1) :: R) => some (some (.cfg_BR (bumpHead (bumpHead L)) (0 :: d :: R)))
  | _ => none

-- R:rule_AR_add_two_succ
def dmR34 : DMSt → Option (Option DMSt)
  | .cfg_AR ((a + 2) :: L) ((d + 1) :: R) => some (some (.cfg_AR (a :: L) (1 :: d :: R)))
  | _ => none

-- R:turnaround_FL_singleton_to_AR_one
def dmR35 : DMSt → Option (Option DMSt)
  | .cfg_FL (a :: L) [d] => some (some (.cfg_AR ((a + d + 1) :: L) [1]))
  | _ => none

-- R:turnaround_AR_two_zero_one
def dmR36 : DMSt → Option (Option DMSt)
  | .cfg_AR (2 :: 0 :: L) [1] => some (some (.cfg_AR (0 :: bumpHead L) [1, 3]))
  | _ => none

-- R:turnaround_AR_zero_three
def dmR37 : DMSt → Option (Option DMSt)
  | .cfg_AR L [0, 3] => some (some (.cfg_AR (0 :: bumpHead L) [1, 3]))
  | _ => none

-- R:turnaround_AR_zero_three_to_BR
def dmR38 : DMSt → Option (Option DMSt)
  | .cfg_AR (a :: L') [0, 3] => some (some (.cfg_BR (a :: L') [2, 0, 3]))
  | _ => none

-- R:turnaround_AR_zero_add_two_zero_three
def dmR39 : DMSt → Option (Option DMSt)
  | .cfg_AR L [0, d + 2, 0, 3] => some (some (.cfg_BR (d :: 0 :: L) [4, 0, 3]))
  | _ => none

-- R:turnaround_AR_zero_zero_three
def dmR40 : DMSt → Option (Option DMSt)
  | .cfg_AR L [0, 0, 3] => some (some (.cfg_BR (bumpHead (bumpHead L)) [0, 0, 1]))
  | _ => none

-- R:turnaround_AR_zero_one_three
def dmR41 : DMSt → Option (Option DMSt)
  | .cfg_AR L [0, 1, 3] => some (some (.cfg_BR (0 :: L) [2, 2]))
  | _ => none

-- R:turnaround_AR_zero_one_three_zero
def dmR42 : DMSt → Option (Option DMSt)
  | .cfg_AR (0 :: L') [0, 1, 3] => some (some (.cfg_BR (bumpHead L') [0, 3, 2]))
  | _ => none

-- R:turnaround_AR_zero_one_three_one
def dmR43 : DMSt → Option (Option DMSt)
  | .cfg_AR (1 :: L') [0, 1, 3] => some (some (.cfg_BR (bumpHead (bumpHead L')) [0, 3, 2]))
  | _ => none

-- R:turnaround_AR_zero_one_three_add_two
def dmR44 : DMSt → Option (Option DMSt)
  | .cfg_AR ((a + 2) :: L') [0, 1, 3] => some (some (.cfg_AR (a :: L') [1, 3, 2]))
  | _ => none

-- R:turnaround_AR_zero_zero_three_cons
def dmR45 : DMSt → Option (Option DMSt)
  | .cfg_AR (a :: L') [0, 0, 3] => some (some (.cfg_BR (a :: L') [2, 0, 1]))
  | _ => none

def dmPad : DMSt → DMSt
  | .cfg_AR a0 a1 => .cfg_AR a0 a1
  | .cfg_BR a0 a1 => .cfg_BR a0 a1
  | .cfg_FL a0 a1 => .cfg_FL a0 a1
  | .evalStackCfg1 a0 a1 a2 => .evalStackCfg1 a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s <|> dmR32 s <|> dmR33 s <|> dmR34 s <|> dmR35 s <|> dmR36 s <|> dmR37 s <|> dmR38 s <|> dmR39 s <|> dmR40 s <|> dmR41 s <|> dmR42 s <|> dmR43 s <|> dmR44 s <|> dmR45 s

def dmStart : DMSt := .evalStackCfg1 (.AR) ([2, 0]) ([1])

def dmDown : DMSt → Option DMSt
  | .evalStackCfg1 .BR L R => some (.cfg_BR L R)
  | .evalStackCfg1 .FL L R => some (.cfg_FL L R)
  | .evalStackCfg1 .AR L R => some (.cfg_AR L R)
  | .evalStackCfg1 .FL_0 L R => some (.cfg_FL (0 :: L) R)
  | _ => none

def dmUp : DMSt → Option DMSt
  | .cfg_BR L R => some (.evalStackCfg1 .BR L R)
  | .cfg_FL L R => some (.evalStackCfg1 .FL L R)
  | .cfg_AR L R => some (.evalStackCfg1 .AR L R)
  | _ => none

def dmForms (s : DMSt) : List DMSt :=
  let d := dmDown s
  [some s, d, d.bind dmDown, dmUp s, d.bind dmUp].filterMap id

def dmNorm (s : DMSt) : List DMSt :=
  ([] : List (Option (Option DMSt))).filterMap (·.bind id)

def dmStep (s : DMSt) : Option DMSt :=
  let s := dmPad s
  match dmStep0 s with
  | some r => r
  | none =>
    let l := dmForms s
    match l.findSome? dmStep0 with
    | some r => r
    | none => ((l.flatMap fun x => (dmNorm x).flatMap dmForms).findSome? dmStep0).bind id

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .cfg_AR a0 a1 => cfg_AR a0 a1
  | .cfg_BR a0 a1 => cfg_BR a0 a1
  | .cfg_FL a0 a1 => cfg_FL a0 a1
  | .evalStackCfg1 a0 a1 a2 => evalStackCfg1 a0 a1 a2

def dmStr (s : DMSt) : String := cfgStr (dmCfg s)
def dmWid (s : DMSt) : Nat := cfgWid (dmCfg s)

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

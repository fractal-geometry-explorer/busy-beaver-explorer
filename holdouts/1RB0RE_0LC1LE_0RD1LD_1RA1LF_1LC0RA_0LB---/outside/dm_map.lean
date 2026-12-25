/-
Runnable copy of DeepMind's macro steps for 1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LB---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB0RE_0LC1LE_0RD1LD_1RA1LF_1LC0RA_0LBHHH/Proof.lean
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

inductive SegMode where
  | mCL
  | mCL0
  | mCL00
  | mEL
  | mEL0
  | mEL00
deriving Repr

def lWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: lWord z

def encLeft : List ℕ → zB
  | [] => default
  | z :: L => lWord z +> encLeft L

inductive Sep3 where
  | s0
  | s1
  | s2
deriving Repr

def onesSep3 : ℕ → Sep3 → List (Fin 2)
  | 0, .s0 => [0]
  | 0, .s1 => [0, 0]
  | 0, .s2 => [0, 0, 0]
  | d + 1, s => 1 :: onesSep3 d s

def rWord (p : ℕ × Sep3) : List (Fin 2) := 1 :: onesSep3 p.1 p.2

def encRight : List (ℕ × Sep3) → zB
  | [] => default
  | p :: R => rWord p +> encRight R

def evalSegCfg : SegMode → List ℕ → List (ℕ × Sep3) → Cfg (Fin 2) (Fin 6)
  | .mCL, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id []) (encRight R))
  | .mCL0, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0]) (encRight R))
  | .mCL00, L, R => (applyView (.id []) (encLeft L)) <{{2}} (applyView (.id [0, 0]) (encRight R))
  | .mEL, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id []) (encRight R))
  | .mEL0, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0]) (encRight R))
  | .mEL00, L, R => (applyView (.id []) (encLeft L)) <{{4}} (applyView (.id [0, 0]) (encRight R))

def bump1R : List (ℕ × Sep3) → List (ℕ × Sep3)
  | [] => [(0, .s0)]
  | (d, s) :: xs => (d + 1, s) :: xs

def push0L : List ℕ → List ℕ
  | [] => []
  | z :: xs => (z + 1) :: xs

inductive DMSt where
  | evalSegCfg (a0 : SegMode) (a1 : List ℕ) (a2 : List (ℕ × Sep3))
deriving Repr

-- R:step_mEL_loop
def dmR0 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: Lt) ((0, .s0) :: Rt) => some (some (.evalSegCfg .mEL (push0L (push0L (push0L Lt))) Rt))
  | _ => none

-- R:step_mCL_1
def dmR1 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] [] => some (some (.evalSegCfg .mCL (0 :: (0 :: [])) []))
  | _ => none

-- R:step_mCL_2
def dmR2 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] ((0, .s0) :: rt2) => some (some (.evalSegCfg .mCL00 [] ((0, .s0) :: rt2)))
  | _ => none

-- R:step_mCL_3
def dmR3 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] ((0, .s1) :: rt2) => some (some (.evalSegCfg .mCL00 [] ((0, .s1) :: rt2)))
  | _ => none

-- R:step_mCL_4
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] ((0, .s2) :: rt2) => some (some (.evalSegCfg .mCL00 [] ((0, .s2) :: rt2)))
  | _ => none

-- R:step_mCL_5
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mCL00 [] (((r2 + 1), .s0) :: rt2)))
  | _ => none

-- R:step_mCL_6
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mCL00 [] (((r2 + 1), .s1) :: rt2)))
  | _ => none

-- R:step_mCL_7
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL [] (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mCL00 [] (((r2 + 1), .s2) :: rt2)))
  | _ => none

-- R:step_mCL_8
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) [] => some (some (.evalSegCfg .mEL (2 :: []) []))
  | _ => none

-- R:step_mCL_9
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) ((0, .s0) :: rt3) => some (some (.evalSegCfg .mEL0 (0 :: (1 :: [])) rt3))
  | _ => none

-- R:step_mCL_10
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) ((0, .s1) :: rt3) => some (some (.evalSegCfg .mEL00 (0 :: (1 :: [])) rt3))
  | _ => none

-- R:step_mCL_11
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) ((0, .s2) :: rt3) => some (some (.evalSegCfg .mCL00 (0 :: (2 :: [])) rt3))
  | _ => none

-- R:step_mCL_12
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) (((r3 + 1), .s0) :: rt3) => some (some (.evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s0) :: rt3)))
  | _ => none

-- R:step_mCL_13
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) (((r3 + 1), .s1) :: rt3) => some (some (.evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s1) :: rt3)))
  | _ => none

-- R:step_mCL_14
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: []) (((r3 + 1), .s2) :: rt3) => some (some (.evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s2) :: rt3)))
  | _ => none

-- R:step_mCL_15
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: [])) R => some (some (.evalSegCfg .mCL00 [] (bump1R (bump1R R))))
  | _ => none

-- R:step_mCL_16_halt
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: (0 :: lt3))) R => some none
  | _ => none

-- R:step_mCL_17
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: (1 :: []))) R => some (some (.evalSegCfg .mEL [] ((0, .s0) :: (bump1R (bump1R R)))))
  | _ => none

-- R:step_mCL_18
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: (1 :: (0 :: lt5)))) R => some (some (.evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: (bump1R (bump1R R)))))
  | _ => none

-- R:step_mCL_19
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R => some (some (.evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: (bump1R (bump1R R)))))
  | _ => none

-- R:step_mCL_20
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: (2 :: lt3))) R => some (some (.evalSegCfg .mCL00 (0 :: lt3) (bump1R (bump1R R))))
  | _ => none

-- R:step_mCL_21
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: (0 :: ((l5 + 3) :: lt3))) R => some (some (.evalSegCfg .mCL00 ((l5 + 1) :: lt3) (bump1R (bump1R R))))
  | _ => none

-- R:step_mCL_22
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) [] => some (some (.evalSegCfg .mEL (2 :: (l2 :: lt2)) []))
  | _ => none

-- R:step_mCL_23
def dmR23 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s0) :: rt3) => some (some (.evalSegCfg .mEL0 (0 :: (1 :: (l2 :: lt2))) rt3))
  | _ => none

-- R:step_mCL_24
def dmR24 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s1) :: rt3) => some (some (.evalSegCfg .mEL00 (0 :: (1 :: (l2 :: lt2))) rt3))
  | _ => none

-- R:step_mCL_25
def dmR25 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) ((0, .s2) :: rt3) => some (some (.evalSegCfg .mCL00 (0 :: (2 :: (l2 :: lt2))) rt3))
  | _ => none

-- R:step_mCL_26
def dmR26 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s0) :: rt3) => some (some (.evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s0) :: rt3)))
  | _ => none

-- R:step_mCL_27
def dmR27 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s1) :: rt3) => some (some (.evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s1) :: rt3)))
  | _ => none

-- R:step_mCL_28
def dmR28 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (0 :: ((l2 + 1) :: lt2)) (((r3 + 1), .s2) :: rt3) => some (some (.evalSegCfg .mEL (0 :: (1 :: (l2 :: lt2))) ((r3, .s2) :: rt3)))
  | _ => none

-- R:step_mCL_29
def dmR29 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l1 + 1) :: lt1) [] => some (some (.evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) []))
  | _ => none

-- R:step_mCL_30
def dmR30 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: []) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL [] ((0, .s0) :: ((0, .s0) :: rt2))))
  | _ => none

-- R:step_mCL_31
def dmR31 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s0) :: rt2))))
  | _ => none

-- R:step_mCL_32
def dmR32 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s0) :: rt2))))
  | _ => none

-- R:step_mCL_33
def dmR33 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (2 :: lt1) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: lt1) ((0, .s0) :: rt2)))
  | _ => none

-- R:step_mCL_34
def dmR34 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s0) :: rt2)))
  | _ => none

-- R:step_mCL_35
def dmR35 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: []) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL [] ((0, .s0) :: ((0, .s1) :: rt2))))
  | _ => none

-- R:step_mCL_36
def dmR36 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s1) :: rt2))))
  | _ => none

-- R:step_mCL_37
def dmR37 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s1) :: rt2))))
  | _ => none

-- R:step_mCL_38
def dmR38 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (2 :: lt1) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: lt1) ((0, .s1) :: rt2)))
  | _ => none

-- R:step_mCL_39
def dmR39 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s1) :: rt2)))
  | _ => none

-- R:step_mCL_40
def dmR40 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: []) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL [] ((0, .s0) :: ((0, .s2) :: rt2))))
  | _ => none

-- R:step_mCL_41
def dmR41 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: (0 :: lt4)) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: ((0, .s2) :: rt2))))
  | _ => none

-- R:step_mCL_42
def dmR42 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: ((0, .s2) :: rt2))))
  | _ => none

-- R:step_mCL_43
def dmR43 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (2 :: lt1) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: lt1) ((0, .s2) :: rt2)))
  | _ => none

-- R:step_mCL_44
def dmR44 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l4 + 3) :: lt1) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mCL00 ((l4 + 1) :: lt1) ((0, .s2) :: rt2)))
  | _ => none

-- R:step_mCL_45
def dmR45 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: []) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s0) :: rt2))))
  | _ => none

-- R:step_mCL_46
def dmR46 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s0) :: rt2))))
  | _ => none

-- R:step_mCL_47
def dmR47 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s0) :: rt2))))
  | _ => none

-- R:step_mCL_48
def dmR48 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s0) :: rt2)))
  | _ => none

-- R:step_mCL_49
def dmR49 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s0) :: rt2)))
  | _ => none

-- R:step_mCL_50
def dmR50 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: []) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s1) :: rt2))))
  | _ => none

-- R:step_mCL_51
def dmR51 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s1) :: rt2))))
  | _ => none

-- R:step_mCL_52
def dmR52 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s1) :: rt2))))
  | _ => none

-- R:step_mCL_53
def dmR53 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s1) :: rt2)))
  | _ => none

-- R:step_mCL_54
def dmR54 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s1) :: rt2)))
  | _ => none

-- R:step_mCL_55
def dmR55 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: []) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mEL [] ((0, .s0) :: (((r2 + 1), .s2) :: rt2))))
  | _ => none

-- R:step_mCL_56
def dmR56 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: (0 :: lt4)) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: lt4) ((0, .s0) :: (((r2 + 1), .s2) :: rt2))))
  | _ => none

-- R:step_mCL_57
def dmR57 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (1 :: ((l4 + 1) :: lt4)) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mEL ((l4 + 1) :: lt4) ((0, .s0) :: (((r2 + 1), .s2) :: rt2))))
  | _ => none

-- R:step_mCL_58
def dmR58 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL (2 :: lt1) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: lt1) (((r2 + 1), .s2) :: rt2)))
  | _ => none

-- R:step_mCL_59
def dmR59 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL ((l4 + 3) :: lt1) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mCL00 ((l4 + 1) :: lt1) (((r2 + 1), .s2) :: rt2)))
  | _ => none

-- R:step_mCL0_60
def dmR60 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] [] => some (some (.evalSegCfg .mCL (0 :: (0 :: [])) []))
  | _ => none

-- R:step_mCL0_61
def dmR61 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL (2 :: []) rt2))
  | _ => none

-- R:step_mCL0_62
def dmR62 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL0 (2 :: []) rt2))
  | _ => none

-- R:step_mCL0_63
def dmR63 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL00 (2 :: []) rt2))
  | _ => none

-- R:step_mCL0_64
def dmR64 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] ((1, .s0) :: rt2) => some (some (.evalSegCfg .mEL0 (0 :: (1 :: [])) rt2))
  | _ => none

-- R:step_mCL0_65
def dmR65 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] (((r3 + 2), .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s0) :: rt2)))
  | _ => none

-- R:step_mCL0_66
def dmR66 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] ((1, .s1) :: rt2) => some (some (.evalSegCfg .mEL00 (0 :: (1 :: [])) rt2))
  | _ => none

-- R:step_mCL0_67
def dmR67 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] (((r3 + 2), .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s1) :: rt2)))
  | _ => none

-- R:step_mCL0_68
def dmR68 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] ((1, .s2) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: (2 :: [])) rt2))
  | _ => none

-- R:step_mCL0_69
def dmR69 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 [] (((r3 + 2), .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (1 :: [])) ((r3, .s2) :: rt2)))
  | _ => none

-- R:step_mCL0_70
def dmR70 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: []) R => some (some (.evalSegCfg .mEL (2 :: []) R))
  | _ => none

-- R:step_mCL0_71
def dmR71 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: [])) R => some (some (.evalSegCfg .mCL00 [] ((1, .s0) :: R)))
  | _ => none

-- R:step_mCL0_72_halt
def dmR72 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: (0 :: lt3))) R => some none
  | _ => none

-- R:step_mCL0_73
def dmR73 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: (1 :: []))) R => some (some (.evalSegCfg .mEL [] ((0, .s0) :: ((1, .s0) :: R))))
  | _ => none

-- R:step_mCL0_74
def dmR74 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: (1 :: (0 :: lt5)))) R => some (some (.evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: ((1, .s0) :: R))))
  | _ => none

-- R:step_mCL0_75
def dmR75 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R => some (some (.evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: ((1, .s0) :: R))))
  | _ => none

-- R:step_mCL0_76
def dmR76 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: (2 :: lt3))) R => some (some (.evalSegCfg .mCL00 (0 :: lt3) ((1, .s0) :: R)))
  | _ => none

-- R:step_mCL0_77
def dmR77 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: (0 :: ((l5 + 3) :: lt3))) R => some (some (.evalSegCfg .mCL00 ((l5 + 1) :: lt3) ((1, .s0) :: R)))
  | _ => none

-- R:step_mCL0_78
def dmR78 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 (0 :: ((l2 + 1) :: lt2)) R => some (some (.evalSegCfg .mEL (2 :: (l2 :: lt2)) R))
  | _ => none

-- R:step_mCL0_79
def dmR79 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) [] => some (some (.evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) []))
  | _ => none

-- R:step_mCL0_80
def dmR80 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL (2 :: ((l1 + 1) :: lt1)) rt2))
  | _ => none

-- R:step_mCL0_81
def dmR81 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL0 (2 :: ((l1 + 1) :: lt1)) rt2))
  | _ => none

-- R:step_mCL0_82
def dmR82 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL00 (2 :: ((l1 + 1) :: lt1)) rt2))
  | _ => none

-- R:step_mCL0_83
def dmR83 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((1, .s0) :: rt2) => some (some (.evalSegCfg .mEL0 (0 :: (1 :: ((l1 + 1) :: lt1))) rt2))
  | _ => none

-- R:step_mCL0_84
def dmR84 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) (((r3 + 2), .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (1 :: ((l1 + 1) :: lt1))) ((r3, .s0) :: rt2)))
  | _ => none

-- R:step_mCL0_85
def dmR85 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((1, .s1) :: rt2) => some (some (.evalSegCfg .mEL00 (0 :: (1 :: ((l1 + 1) :: lt1))) rt2))
  | _ => none

-- R:step_mCL0_86
def dmR86 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) (((r3 + 2), .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (1 :: ((l1 + 1) :: lt1))) ((r3, .s1) :: rt2)))
  | _ => none

-- R:step_mCL0_87
def dmR87 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) ((1, .s2) :: rt2) => some (some (.evalSegCfg .mCL00 (0 :: (2 :: ((l1 + 1) :: lt1))) rt2))
  | _ => none

-- R:step_mCL0_88
def dmR88 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL0 ((l1 + 1) :: lt1) (((r3 + 2), .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (1 :: ((l1 + 1) :: lt1))) ((r3, .s2) :: rt2)))
  | _ => none

-- R:step_mCL00_89
def dmR89 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] [] => some (some (.evalSegCfg .mCL (0 :: (0 :: [])) []))
  | _ => none

-- R:step_mCL00_90
def dmR90 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: [])) ((0, .s0) :: rt2)))
  | _ => none

-- R:step_mCL00_91
def dmR91 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: [])) ((0, .s1) :: rt2)))
  | _ => none

-- R:step_mCL00_92
def dmR92 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: [])) ((0, .s2) :: rt2)))
  | _ => none

-- R:step_mCL00_93
def dmR93 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: [])) (((r2 + 1), .s0) :: rt2)))
  | _ => none

-- R:step_mCL00_94
def dmR94 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: [])) (((r2 + 1), .s1) :: rt2)))
  | _ => none

-- R:step_mCL00_95
def dmR95 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 [] (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: [])) (((r2 + 1), .s2) :: rt2)))
  | _ => none

-- R:step_mCL00_96
def dmR96 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: []) R => some (some (.evalSegCfg .mEL0 (2 :: []) R))
  | _ => none

-- R:step_mCL00_97
def dmR97 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: [])) R => some (some (.evalSegCfg .mCL00 [] ((1, .s1) :: R)))
  | _ => none

-- R:step_mCL00_98_halt
def dmR98 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: (0 :: lt3))) R => some none
  | _ => none

-- R:step_mCL00_99
def dmR99 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: (1 :: []))) R => some (some (.evalSegCfg .mEL [] ((0, .s0) :: ((1, .s1) :: R))))
  | _ => none

-- R:step_mCL00_100
def dmR100 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: (1 :: (0 :: lt5)))) R => some (some (.evalSegCfg .mEL (0 :: lt5) ((0, .s0) :: ((1, .s1) :: R))))
  | _ => none

-- R:step_mCL00_101
def dmR101 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: (1 :: ((l5 + 1) :: lt5)))) R => some (some (.evalSegCfg .mEL ((l5 + 1) :: lt5) ((0, .s0) :: ((1, .s1) :: R))))
  | _ => none

-- R:step_mCL00_102
def dmR102 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: (2 :: lt3))) R => some (some (.evalSegCfg .mCL00 (0 :: lt3) ((1, .s1) :: R)))
  | _ => none

-- R:step_mCL00_103
def dmR103 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: (0 :: ((l5 + 3) :: lt3))) R => some (some (.evalSegCfg .mCL00 ((l5 + 1) :: lt3) ((1, .s1) :: R)))
  | _ => none

-- R:step_mCL00_104
def dmR104 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 (0 :: ((l2 + 1) :: lt2)) R => some (some (.evalSegCfg .mEL0 (2 :: (l2 :: lt2)) R))
  | _ => none

-- R:step_mCL00_105
def dmR105 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) [] => some (some (.evalSegCfg .mCL (0 :: (0 :: ((l1 + 1) :: lt1))) []))
  | _ => none

-- R:step_mCL00_106
def dmR106 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) ((0, .s0) :: rt2)))
  | _ => none

-- R:step_mCL00_107
def dmR107 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) ((0, .s1) :: rt2)))
  | _ => none

-- R:step_mCL00_108
def dmR108 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) ((0, .s2) :: rt2)))
  | _ => none

-- R:step_mCL00_109
def dmR109 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) (((r2 + 1), .s0) :: rt2)))
  | _ => none

-- R:step_mCL00_110
def dmR110 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) (((r2 + 1), .s1) :: rt2)))
  | _ => none

-- R:step_mCL00_111
def dmR111 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mCL00 ((l1 + 1) :: lt1) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (0 :: ((l1 + 1) :: lt1))) (((r2 + 1), .s2) :: rt2)))
  | _ => none

-- R:step_mEL_112
def dmR112 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] [] => some (some (.evalSegCfg .mCL [] ((0, .s0) :: [])))
  | _ => none

-- R:step_mEL_113
def dmR113 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) [] => some (some (.evalSegCfg .mCL (0 :: (push0L lt1)) []))
  | _ => none

-- R:step_mEL_114
def dmR114 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) [] => some (some (.evalSegCfg .mCL (0 :: lt1) ((0, .s0) :: [])))
  | _ => none

-- R:step_mEL_115
def dmR115 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) [] => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) ((0, .s0) :: [])))
  | _ => none

-- R:step_mEL_116
def dmR116 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] ((0, .s0) :: Rt) => some (some (.evalSegCfg .mCL [] ((1, .s0) :: Rt)))
  | _ => none

-- R:step_mEL_117
def dmR117 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) ((0, .s0) :: Rt) => some (some (.evalSegCfg .mCL (0 :: lt1) ((1, .s0) :: Rt)))
  | _ => none

-- R:step_mEL_118
def dmR118 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) ((0, .s0) :: Rt) => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) ((1, .s0) :: Rt)))
  | _ => none

-- R:step_mEL_119
def dmR119 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] ((0, .s1) :: Rt) => some (some (.evalSegCfg .mCL [] ((1, .s1) :: Rt)))
  | _ => none

-- R:step_mEL_120
def dmR120 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) ((0, .s1) :: Rt) => some (some (.evalSegCfg .mEL0 (push0L (push0L (push0L lt1))) Rt))
  | _ => none

-- R:step_mEL_121
def dmR121 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) ((0, .s1) :: Rt) => some (some (.evalSegCfg .mCL (0 :: lt1) ((1, .s1) :: Rt)))
  | _ => none

-- R:step_mEL_122
def dmR122 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) ((0, .s1) :: Rt) => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) ((1, .s1) :: Rt)))
  | _ => none

-- R:step_mEL_123
def dmR123 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] ((0, .s2) :: Rt) => some (some (.evalSegCfg .mCL [] ((1, .s2) :: Rt)))
  | _ => none

-- R:step_mEL_124
def dmR124 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) ((0, .s2) :: Rt) => some (some (.evalSegCfg .mEL00 (push0L (push0L (push0L lt1))) Rt))
  | _ => none

-- R:step_mEL_125
def dmR125 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) ((0, .s2) :: Rt) => some (some (.evalSegCfg .mCL (0 :: lt1) ((1, .s2) :: Rt)))
  | _ => none

-- R:step_mEL_126
def dmR126 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) ((0, .s2) :: Rt) => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) ((1, .s2) :: Rt)))
  | _ => none

-- R:step_mEL_127
def dmR127 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] (((d + 1), .s0) :: Rt) => some (some (.evalSegCfg .mCL [] (((d + 2), .s0) :: Rt)))
  | _ => none

-- R:step_mEL_128
def dmR128 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) ((1, .s0) :: Rt) => some (some (.evalSegCfg .mEL0 (0 :: (push0L (push0L lt1))) Rt))
  | _ => none

-- R:step_mEL_129
def dmR129 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) (((r3 + 2), .s0) :: Rt) => some (some (.evalSegCfg .mEL (0 :: (push0L (push0L lt1))) ((r3, .s0) :: Rt)))
  | _ => none

-- R:step_mEL_130
def dmR130 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) (((d + 1), .s0) :: Rt) => some (some (.evalSegCfg .mCL (0 :: lt1) (((d + 2), .s0) :: Rt)))
  | _ => none

-- R:step_mEL_131
def dmR131 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) (((d + 1), .s0) :: Rt) => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) (((d + 2), .s0) :: Rt)))
  | _ => none

-- R:step_mEL_132
def dmR132 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] (((d + 1), .s1) :: Rt) => some (some (.evalSegCfg .mCL [] (((d + 2), .s1) :: Rt)))
  | _ => none

-- R:step_mEL_133
def dmR133 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) ((1, .s1) :: Rt) => some (some (.evalSegCfg .mEL00 (0 :: (push0L (push0L lt1))) Rt))
  | _ => none

-- R:step_mEL_134
def dmR134 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) (((r3 + 2), .s1) :: Rt) => some (some (.evalSegCfg .mEL (0 :: (push0L (push0L lt1))) ((r3, .s1) :: Rt)))
  | _ => none

-- R:step_mEL_135
def dmR135 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) (((d + 1), .s1) :: Rt) => some (some (.evalSegCfg .mCL (0 :: lt1) (((d + 2), .s1) :: Rt)))
  | _ => none

-- R:step_mEL_136
def dmR136 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) (((d + 1), .s1) :: Rt) => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) (((d + 2), .s1) :: Rt)))
  | _ => none

-- R:step_mEL_137
def dmR137 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL [] (((d + 1), .s2) :: Rt) => some (some (.evalSegCfg .mCL [] (((d + 2), .s2) :: Rt)))
  | _ => none

-- R:step_mEL_138
def dmR138 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) ((1, .s2) :: Rt) => some (some (.evalSegCfg .mCL00 (0 :: (push0L (push0L (push0L lt1)))) Rt))
  | _ => none

-- R:step_mEL_139
def dmR139 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (0 :: lt1) (((r3 + 2), .s2) :: Rt) => some (some (.evalSegCfg .mEL (0 :: (push0L (push0L lt1))) ((r3, .s2) :: Rt)))
  | _ => none

-- R:step_mEL_140
def dmR140 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL (1 :: lt1) (((d + 1), .s2) :: Rt) => some (some (.evalSegCfg .mCL (0 :: lt1) (((d + 2), .s2) :: Rt)))
  | _ => none

-- R:step_mEL_141
def dmR141 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL ((l2 + 2) :: lt1) (((d + 1), .s2) :: Rt) => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) (((d + 2), .s2) :: Rt)))
  | _ => none

-- R:step_mEL0_142
def dmR142 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 [] R => some (some (.evalSegCfg .mCL [] ((0, .s0) :: R)))
  | _ => none

-- R:step_mEL0_143
def dmR143 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) [] => some (some (.evalSegCfg .mCL (0 :: (push0L lt1)) []))
  | _ => none

-- R:step_mEL0_144
def dmR144 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) ((0, .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (push0L lt1)) ((0, .s0) :: rt2)))
  | _ => none

-- R:step_mEL0_145
def dmR145 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) ((0, .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (push0L lt1)) ((0, .s1) :: rt2)))
  | _ => none

-- R:step_mEL0_146
def dmR146 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) ((0, .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (push0L lt1)) ((0, .s2) :: rt2)))
  | _ => none

-- R:step_mEL0_147
def dmR147 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) (((r2 + 1), .s0) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (push0L lt1)) (((r2 + 1), .s0) :: rt2)))
  | _ => none

-- R:step_mEL0_148
def dmR148 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) (((r2 + 1), .s1) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (push0L lt1)) (((r2 + 1), .s1) :: rt2)))
  | _ => none

-- R:step_mEL0_149
def dmR149 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (0 :: lt1) (((r2 + 1), .s2) :: rt2) => some (some (.evalSegCfg .mEL (0 :: (push0L lt1)) (((r2 + 1), .s2) :: rt2)))
  | _ => none

-- R:step_mEL0_150
def dmR150 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 (1 :: lt1) R => some (some (.evalSegCfg .mCL (0 :: lt1) ((0, .s0) :: R)))
  | _ => none

-- R:step_mEL0_151
def dmR151 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL0 ((l2 + 2) :: lt1) R => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) ((0, .s0) :: R)))
  | _ => none

-- R:step_mEL00_152
def dmR152 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL00 [] R => some (some (.evalSegCfg .mCL [] ((0, .s1) :: R)))
  | _ => none

-- R:step_mEL00_153
def dmR153 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL00 (0 :: lt1) R => some (some (.evalSegCfg .mCL0 (0 :: (push0L lt1)) R))
  | _ => none

-- R:step_mEL00_154
def dmR154 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL00 (1 :: lt1) R => some (some (.evalSegCfg .mCL (0 :: lt1) ((0, .s1) :: R)))
  | _ => none

-- R:step_mEL00_155
def dmR155 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL00 ((l2 + 2) :: lt1) R => some (some (.evalSegCfg .mCL ((l2 + 1) :: lt1) ((0, .s1) :: R)))
  | _ => none

-- R:step_mEL_drain
def dmR156 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mEL L R => some none
  | _ => none

-- R:segmented_step_sound
def dmR157 : DMSt → Option (Option DMSt)
  | .evalSegCfg m L R => some none
  | _ => none

def dmPad : DMSt → DMSt
  | .evalSegCfg a0 a1 a2 => .evalSegCfg a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s <|> dmR32 s <|> dmR33 s <|> dmR34 s <|> dmR35 s <|> dmR36 s <|> dmR37 s <|> dmR38 s <|> dmR39 s <|> dmR40 s <|> dmR41 s <|> dmR42 s <|> dmR43 s <|> dmR44 s <|> dmR45 s <|> dmR46 s <|> dmR47 s <|> dmR48 s <|> dmR49 s <|> dmR50 s <|> dmR51 s <|> dmR52 s <|> dmR53 s <|> dmR54 s <|> dmR55 s <|> dmR56 s <|> dmR57 s <|> dmR58 s <|> dmR59 s <|> dmR60 s <|> dmR61 s <|> dmR62 s <|> dmR63 s <|> dmR64 s <|> dmR65 s <|> dmR66 s <|> dmR67 s <|> dmR68 s <|> dmR69 s <|> dmR70 s <|> dmR71 s <|> dmR72 s <|> dmR73 s <|> dmR74 s <|> dmR75 s <|> dmR76 s <|> dmR77 s <|> dmR78 s <|> dmR79 s <|> dmR80 s <|> dmR81 s <|> dmR82 s <|> dmR83 s <|> dmR84 s <|> dmR85 s <|> dmR86 s <|> dmR87 s <|> dmR88 s <|> dmR89 s <|> dmR90 s <|> dmR91 s <|> dmR92 s <|> dmR93 s <|> dmR94 s <|> dmR95 s <|> dmR96 s <|> dmR97 s <|> dmR98 s <|> dmR99 s <|> dmR100 s <|> dmR101 s <|> dmR102 s <|> dmR103 s <|> dmR104 s <|> dmR105 s <|> dmR106 s <|> dmR107 s <|> dmR108 s <|> dmR109 s <|> dmR110 s <|> dmR111 s <|> dmR112 s <|> dmR113 s <|> dmR114 s <|> dmR115 s <|> dmR116 s <|> dmR117 s <|> dmR118 s <|> dmR119 s <|> dmR120 s <|> dmR121 s <|> dmR122 s <|> dmR123 s <|> dmR124 s <|> dmR125 s <|> dmR126 s <|> dmR127 s <|> dmR128 s <|> dmR129 s <|> dmR130 s <|> dmR131 s <|> dmR132 s <|> dmR133 s <|> dmR134 s <|> dmR135 s <|> dmR136 s <|> dmR137 s <|> dmR138 s <|> dmR139 s <|> dmR140 s <|> dmR141 s <|> dmR142 s <|> dmR143 s <|> dmR144 s <|> dmR145 s <|> dmR146 s <|> dmR147 s <|> dmR148 s <|> dmR149 s <|> dmR150 s <|> dmR151 s <|> dmR152 s <|> dmR153 s <|> dmR154 s <|> dmR155 s <|> dmR156 s <|> dmR157 s

def dmStart : DMSt := .evalSegCfg .mCL (0 :: []) []

def dmStep (s : DMSt) : Option DMSt := match dmStep0 (dmPad s) with | some r => r | none => none

def dmCfg : DMSt → Cfg (Fin 2) (Fin 6)
  | .evalSegCfg a0 a1 a2 => evalSegCfg a0 a1 a2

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

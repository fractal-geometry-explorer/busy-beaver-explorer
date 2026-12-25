/-
Runnable copy of DeepMind's macro steps for 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---.

Adapted from google-deepmind/cryptids:
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LBHHH.lean
    (main, commit b4d84c3)
  BusyBeaver/BB6/Accelerations/SegmentedReduction/M_1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LBHHH/Proof.lean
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
  | mBR
  | mB0R
  | mB00R
  | mDR
  | mD0R
  | mAL
  | mA0L
deriving Repr

def onesSepB : ℕ → Bool → List (Fin 2)
  | 0, false => [0]
  | 0, true => [0, 0]
  | d + 1, b => 1 :: onesSepB d b

def lWord (p : ℕ × Bool) : List (Fin 2) := 1 :: onesSepB p.1 p.2

def encLeft : List (ℕ × Bool) → zB
  | [] => default
  | p :: L => lWord p +> encLeft L

def rWord : ℕ → List (Fin 2)
  | 0 => [1]
  | z + 1 => 0 :: rWord z

def encRight : List ℕ → zB
  | [] => default
  | z :: R => rWord z +> encRight R

def evalSegCfg : SegMode → List (ℕ × Bool) → List ℕ → Cfg (Fin 2) (Fin 6)
  | .mBR, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id []) (encLeft L))
  | .mB0R, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id [0]) (encLeft L))
  | .mB00R, L, R => (applyView (.id []) (encRight R)) <{{2}} (applyView (.id [0, 0]) (encLeft L))
  | .mDR, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id []) (encLeft L))
  | .mD0R, L, R => (applyView (.id []) (encRight R)) <{{3}} (applyView (.id [0]) (encLeft L))
  | .mAL, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id []) (encLeft L))
  | .mA0L, L, R => (applyView (.id []) (encRight R)) {{1}}> (applyView (.id [0]) (encLeft L))

def bump1L : List (ℕ × Bool) → List (ℕ × Bool)
  | [] => [(0, false)]
  | (d, b) :: xs => (d + 1, b) :: xs

def push0R : List ℕ → List ℕ
  | [] => []
  | z :: xs => (z + 1) :: xs

inductive DMSt where
  | evalSegCfg (a0 : SegMode) (a1 : List (ℕ × Bool)) (a2 : List ℕ)
deriving Repr

-- R:step_mDR_succ_loop
def dmR0 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR L ((z + 1) :: Rt) => some (some (.evalSegCfg .mDR (bump1L L) (z :: Rt)))
  | _ => none

-- R:step_mBR_1
def dmR1 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L [] => some (some (.evalSegCfg .mAL (bump1L L) (0 :: [])))
  | _ => none

-- R:step_mBR_2
def dmR2 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR [] (0 :: rt1) => some (some (.evalSegCfg .mDR [] (1 :: rt1)))
  | _ => none

-- R:step_mBR_3
def dmR3 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, false) :: lt2) (0 :: rt1) => some (some (.evalSegCfg .mD0R lt2 (0 :: (0 :: rt1))))
  | _ => none

-- R:step_mBR_4
def dmR4 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR ((0, true) :: lt2) (0 :: rt1) => some (some (.evalSegCfg .mBR ((0, false) :: lt2) (1 :: rt1)))
  | _ => none

-- R:step_mBR_5
def dmR5 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR (((l2 + 1), false) :: lt2) (0 :: rt1) => some (some (.evalSegCfg .mDR ((l2, false) :: lt2) (0 :: (0 :: rt1))))
  | _ => none

-- R:step_mBR_6
def dmR6 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR (((l2 + 1), true) :: lt2) (0 :: rt1) => some (some (.evalSegCfg .mDR ((l2, true) :: lt2) (0 :: (0 :: rt1))))
  | _ => none

-- R:step_mBR_7
def dmR7 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: []) => some (some (.evalSegCfg .mB0R (bump1L (bump1L L)) []))
  | _ => none

-- R:step_mBR_8
def dmR8 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: (0 :: [])) => some (some (.evalSegCfg .mBR ((0, true) :: (bump1L (bump1L L))) []))
  | _ => none

-- R:step_mBR_9_halt
def dmR9 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: (0 :: (0 :: rt4))) => some none
  | _ => none

-- R:step_mBR_10
def dmR10 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: (0 :: (1 :: rt4))) => some (some (.evalSegCfg .mAL ((0, true) :: (bump1L (bump1L L))) rt4))
  | _ => none

-- R:step_mBR_11
def dmR11 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: (0 :: (2 :: rt4))) => some (some (.evalSegCfg .mBR ((0, true) :: (bump1L (bump1L L))) (0 :: rt4)))
  | _ => none

-- R:step_mBR_12
def dmR12 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: (0 :: ((r6 + 3) :: rt4))) => some (some (.evalSegCfg .mBR ((0, true) :: (bump1L (bump1L L))) ((r6 + 1) :: rt4)))
  | _ => none

-- R:step_mBR_13
def dmR13 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: (1 :: rt3)) => some (some (.evalSegCfg .mB0R (bump1L (bump1L L)) (0 :: rt3)))
  | _ => none

-- R:step_mBR_14
def dmR14 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L (1 :: ((r4 + 2) :: rt3)) => some (some (.evalSegCfg .mB0R (bump1L (bump1L L)) ((r4 + 1) :: rt3)))
  | _ => none

-- R:step_mBR_15
def dmR15 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mBR L ((r2 + 2) :: rt1) => some (some (.evalSegCfg .mAL (bump1L L) (0 :: (r2 :: rt1))))
  | _ => none

-- R:step_mB0R_16
def dmR16 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L [] => some (some (.evalSegCfg .mAL ((0, false) :: L) (0 :: [])))
  | _ => none

-- R:step_mB0R_17
def dmR17 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (0 :: rt1) => some (some (.evalSegCfg .mDR L (1 :: rt1)))
  | _ => none

-- R:step_mB0R_18
def dmR18 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: []) => some (some (.evalSegCfg .mB0R ((1, false) :: L) []))
  | _ => none

-- R:step_mB0R_19
def dmR19 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: (0 :: [])) => some (some (.evalSegCfg .mBR ((0, true) :: ((1, false) :: L)) []))
  | _ => none

-- R:step_mB0R_20_halt
def dmR20 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: (0 :: (0 :: rt4))) => some none
  | _ => none

-- R:step_mB0R_21
def dmR21 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: (0 :: (1 :: rt4))) => some (some (.evalSegCfg .mAL ((0, true) :: ((1, false) :: L)) rt4))
  | _ => none

-- R:step_mB0R_22
def dmR22 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: (0 :: (2 :: rt4))) => some (some (.evalSegCfg .mBR ((0, true) :: ((1, false) :: L)) (0 :: rt4)))
  | _ => none

-- R:step_mB0R_23
def dmR23 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: (0 :: ((r6 + 3) :: rt4))) => some (some (.evalSegCfg .mBR ((0, true) :: ((1, false) :: L)) ((r6 + 1) :: rt4)))
  | _ => none

-- R:step_mB0R_24
def dmR24 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: (1 :: rt3)) => some (some (.evalSegCfg .mB0R ((1, false) :: L) (0 :: rt3)))
  | _ => none

-- R:step_mB0R_25
def dmR25 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: ((r4 + 2) :: rt3)) => some (some (.evalSegCfg .mB0R ((1, false) :: L) ((r4 + 1) :: rt3)))
  | _ => none

-- R:step_mB0R_26
def dmR26 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L ((r2 + 2) :: rt1) => some (some (.evalSegCfg .mAL ((0, false) :: L) (0 :: (r2 :: rt1))))
  | _ => none

-- R:step_mB00R_27
def dmR27 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L [] => some (some (.evalSegCfg .mAL ((0, true) :: L) (0 :: [])))
  | _ => none

-- R:step_mB00R_28
def dmR28 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (0 :: rt1) => some (some (.evalSegCfg .mD0R L (1 :: rt1)))
  | _ => none

-- R:step_mB00R_29
def dmR29 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: []) => some (some (.evalSegCfg .mB0R ((1, true) :: L) []))
  | _ => none

-- R:step_mB00R_30
def dmR30 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: (0 :: [])) => some (some (.evalSegCfg .mBR ((0, true) :: ((1, true) :: L)) []))
  | _ => none

-- R:step_mB00R_31_halt
def dmR31 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: (0 :: (0 :: rt4))) => some none
  | _ => none

-- R:step_mB00R_32
def dmR32 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: (0 :: (1 :: rt4))) => some (some (.evalSegCfg .mAL ((0, true) :: ((1, true) :: L)) rt4))
  | _ => none

-- R:step_mB00R_33
def dmR33 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: (0 :: (2 :: rt4))) => some (some (.evalSegCfg .mBR ((0, true) :: ((1, true) :: L)) (0 :: rt4)))
  | _ => none

-- R:step_mB00R_34
def dmR34 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: (0 :: ((r6 + 3) :: rt4))) => some (some (.evalSegCfg .mBR ((0, true) :: ((1, true) :: L)) ((r6 + 1) :: rt4)))
  | _ => none

-- R:step_mB00R_35
def dmR35 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: (1 :: rt3)) => some (some (.evalSegCfg .mB0R ((1, true) :: L) (0 :: rt3)))
  | _ => none

-- R:step_mB00R_36
def dmR36 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L (1 :: ((r4 + 2) :: rt3)) => some (some (.evalSegCfg .mB0R ((1, true) :: L) ((r4 + 1) :: rt3)))
  | _ => none

-- R:step_mB00R_37
def dmR37 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB00R L ((r2 + 2) :: rt1) => some (some (.evalSegCfg .mAL ((0, true) :: L) (0 :: (r2 :: rt1))))
  | _ => none

-- R:step_mDR_38
def dmR38 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR L [] => some (some (.evalSegCfg .mDR (bump1L L) []))
  | _ => none

-- R:step_mDR_39
def dmR39 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR [] (0 :: Rt) => some (some (.evalSegCfg .mAL [] (push0R Rt)))
  | _ => none

-- R:step_mDR_40
def dmR40 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR ((0, false) :: lt2) (0 :: Rt) => some (some (.evalSegCfg .mAL ((0, false) :: lt2) (push0R Rt)))
  | _ => none

-- R:step_mDR_41
def dmR41 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR ((0, true) :: lt2) (0 :: Rt) => some (some (.evalSegCfg .mAL ((0, true) :: lt2) (push0R Rt)))
  | _ => none

-- R:step_mDR_42
def dmR42 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR (((l2 + 1), false) :: lt2) (0 :: Rt) => some (some (.evalSegCfg .mAL (((l2 + 1), false) :: lt2) (push0R Rt)))
  | _ => none

-- R:step_mDR_43
def dmR43 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR (((l2 + 1), true) :: lt2) (0 :: Rt) => some (some (.evalSegCfg .mAL (((l2 + 1), true) :: lt2) (push0R Rt)))
  | _ => none

-- R:step_mD0R_44
def dmR44 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD0R L [] => some (some (.evalSegCfg .mDR ((0, false) :: L) []))
  | _ => none

-- R:step_mD0R_45
def dmR45 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD0R L (0 :: rt1) => some (some (.evalSegCfg .mA0L L (push0R rt1)))
  | _ => none

-- R:step_mD0R_46
def dmR46 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD0R L (1 :: rt1) => some (some (.evalSegCfg .mDR ((0, false) :: L) (0 :: rt1)))
  | _ => none

-- R:step_mD0R_47
def dmR47 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mD0R L ((r2 + 2) :: rt1) => some (some (.evalSegCfg .mDR ((0, false) :: L) ((r2 + 1) :: rt1)))
  | _ => none

-- R:step_mAL_48
def dmR48 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL [] [] => some (some (.evalSegCfg .mBR ((0, false) :: []) []))
  | _ => none

-- R:step_mAL_49
def dmR49 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL [] (0 :: rt2) => some (some (.evalSegCfg .mBR ((0, false) :: []) (0 :: rt2)))
  | _ => none

-- R:step_mAL_50
def dmR50 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL [] ((r2 + 1) :: rt2) => some (some (.evalSegCfg .mBR ((0, false) :: []) ((r2 + 1) :: rt2)))
  | _ => none

-- R:step_mAL_51
def dmR51 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL ((0, false) :: lt1) R => some (some (.evalSegCfg .mBR lt1 (1 :: R)))
  | _ => none

-- R:step_mAL_52
def dmR52 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL ((0, true) :: lt1) R => some (some (.evalSegCfg .mB0R lt1 (1 :: R)))
  | _ => none

-- R:step_mAL_53
def dmR53 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL ((1, false) :: lt1) R => some (some (.evalSegCfg .mB0R lt1 (0 :: (0 :: R))))
  | _ => none

-- R:step_mAL_54
def dmR54 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL (((l2 + 2), false) :: lt1) R => some (some (.evalSegCfg .mBR ((l2, false) :: lt1) (0 :: (0 :: R))))
  | _ => none

-- R:step_mAL_55
def dmR55 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL ((1, true) :: lt1) R => some (some (.evalSegCfg .mB00R lt1 (0 :: (0 :: R))))
  | _ => none

-- R:step_mAL_56
def dmR56 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mAL (((l2 + 2), true) :: lt1) R => some (some (.evalSegCfg .mBR ((l2, true) :: lt1) (0 :: (0 :: R))))
  | _ => none

-- R:step_mA0L_57
def dmR57 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mA0L L [] => some (some (.evalSegCfg .mBR (bump1L L) []))
  | _ => none

-- R:step_mA0L_58
def dmR58 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mA0L L (0 :: rt1) => some (some (.evalSegCfg .mBR (bump1L L) (0 :: rt1)))
  | _ => none

-- R:step_mA0L_59
def dmR59 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mA0L L ((r1 + 1) :: rt1) => some (some (.evalSegCfg .mBR (bump1L L) ((r1 + 1) :: rt1)))
  | _ => none

-- R:step_mDR_cons_drain
def dmR60 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mDR L (z :: Rt) => some none
  | _ => none

-- R:step_mB0R_one_drain
def dmR61 : DMSt → Option (Option DMSt)
  | .evalSegCfg .mB0R L (1 :: rt1) => some none
  | _ => none

-- R:segmented_step_sound
def dmR62 : DMSt → Option (Option DMSt)
  | .evalSegCfg m L R => some none
  | _ => none

def dmPad : DMSt → DMSt
  | .evalSegCfg a0 a1 a2 => .evalSegCfg a0 a1 a2

def dmStep0 (s : DMSt) : Option (Option DMSt) :=
  dmR0 s <|> dmR1 s <|> dmR2 s <|> dmR3 s <|> dmR4 s <|> dmR5 s <|> dmR6 s <|> dmR7 s <|> dmR8 s <|> dmR9 s <|> dmR10 s <|> dmR11 s <|> dmR12 s <|> dmR13 s <|> dmR14 s <|> dmR15 s <|> dmR16 s <|> dmR17 s <|> dmR18 s <|> dmR19 s <|> dmR20 s <|> dmR21 s <|> dmR22 s <|> dmR23 s <|> dmR24 s <|> dmR25 s <|> dmR26 s <|> dmR27 s <|> dmR28 s <|> dmR29 s <|> dmR30 s <|> dmR31 s <|> dmR32 s <|> dmR33 s <|> dmR34 s <|> dmR35 s <|> dmR36 s <|> dmR37 s <|> dmR38 s <|> dmR39 s <|> dmR40 s <|> dmR41 s <|> dmR42 s <|> dmR43 s <|> dmR44 s <|> dmR45 s <|> dmR46 s <|> dmR47 s <|> dmR48 s <|> dmR49 s <|> dmR50 s <|> dmR51 s <|> dmR52 s <|> dmR53 s <|> dmR54 s <|> dmR55 s <|> dmR56 s <|> dmR57 s <|> dmR58 s <|> dmR59 s <|> dmR60 s <|> dmR61 s <|> dmR62 s

def dmStart : DMSt := .evalSegCfg .mBR ((0, false) :: []) (1 :: [])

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
